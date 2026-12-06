/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRuntime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRetryClock
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFUniformRejection
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFTupleLaw
import Mathlib.Tactic

/-! Completing a partial table has the product law of exactly its missing
rows. Its mean time accounts for the rejected physical proposals separately. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.RandomIntRAM
open ANTLocal.SmoothRelations
open SEDLSampler SEFCheckpoints
open scoped ENNReal
open Classical

/-- Insert the given suffix without changing any previously collected row. -/
def fill {n k : ℕ} {X : Type*} (t : Fin n → X) (i : ℕ) (xs : Fin k → X) (j : Fin n) : X :=
  if h : i≤j.val ∧ j.val-i<k then xs ⟨j.val-i,h.2⟩ else t j

theorem fill_nil {n} {X : Type*} (t : Fin n → X) (i : ℕ) (xs : Fin 0 → X) :
    fill t i xs=t := by funext j; simp [fill]

theorem fill_full {n} {X : Type*} (t xs : Fin n → X) : fill t 0 xs=xs := by
  funext j; simp [fill,j.isLt]

theorem fill_cons {n k} {X : Type*} (t : Fin n → X) (i : Fin n) (x : X) (xs : Fin k → X) :
    fill t i.val (Fin.cons x xs)=fill (Function.update t i x) (i.val+1) xs := by
  funext j
  by_cases eq : j=i
  · subst j; simp [fill]
  · have neq : j.val≠i.val := fun e=>eq (Fin.ext e)
    by_cases old : j.val < i.val
    · have h : ¬i.val≤j.val := by omega
      have h' : ¬i.val+1≤j.val := by omega
      simp [fill,h,h',Function.update_of_ne eq]
    · have lo : i.val+1≤j.val := by omega
      have low : i.val≤j.val := by omega
      by_cases in_ : j.val-i.val<k+1
      · have inside : j.val-(i.val+1)<k := by omega
        rw [fill,dif_pos ⟨low,in_⟩,fill,dif_pos ⟨lo,inside⟩]
        have id : (⟨j.val-i.val,in_⟩ : Fin (k+1))=(⟨j.val-(i.val+1),inside⟩ : Fin k).succ :=
          Fin.ext (by change j.val-i.val=j.val-(i.val+1)+1;omega)
        rw [id,Fin.cons_succ]
      · have outside : ¬j.val-(i.val+1)<k := by omega
        simp [fill,in_,outside,Function.update_of_ne eq]

variable {P : Program} {p q y : ℕ} [Fact p.Prime] [Fact q.Prime] {γ α : (ZMod p)ˣ}
variable {rt : Runtime (q:=q) P γ α y}

theorem next_row_law {t : SEDLUnits.Rows y → Trial p q} (i : SEDLUnits.Rows y)
    (f : State→ℝ≥0∞) (progress : Progressing P f) (live : ∀z:State,z.status=.running → f z=0)
    (g : Trial p q→ℝ≥0∞)
    (after : ∀ x : Words q.size p.size, ∀h : GoodWord (q:=q) γ α y x, ∀z,
      Holding rt (Function.update t i (decodeRange ⟨x,h.choose⟩)) (i.val+1) z →
        potential P f z=g (decodeRange ⟨x,h.choose⟩)) (s : State) (hs : Holding rt t i.val s) :
    potential P f s=mean (acceptedTrial γ α y) g := by
  classical
  let A : Set (Words q.size p.size) := {x | GoodWord (q:=q) γ α y x}
  letI : Fintype A := Fintype.ofFinite A
  letI : Nonempty A := goodWord_nonempty γ α y (Nat.lt_size_self q).le (Nat.lt_size_self p).le
  let graw (x : Words q.size p.size) := if h : GoodWord (q:=q) γ α y x then g (decodeRange ⟨x,h.choose⟩) else 0
  choose att facts using fun z (hz : Holding rt t i.val z)=>Holding.attempt i z hz
  have cond : potential P f s=mean (PMF.uniformOfFintype A) (fun x=>graw x.val) := by
    rw [←uniform_conditional_mean]
    apply rejection_conditional P _ A _ graw f progress (fun z h=>live z h.active) att _ _ s hs
    · intro z hz x bad
      change ¬GoodWord (q:=q) γ α y x at bad
      simpa only [updated,dif_neg bad,if_neg bad] using ((facts z hz).2 x).1
    · intro z hz x good
      change GoodWord (q:=q) γ α y x at good
      simp only [graw,dif_pos good]
      exact after x good _ (by simpa only [updated,dif_pos good,if_pos good] using ((facts z hz).2 x).1)
  rw [cond,←goodWord_law γ α y (Nat.lt_size_self q).le (Nat.lt_size_self p).le,mean_map]
  congr 1
  funext x
  exact dif_pos x.property

theorem remaining_law (f : State→ℝ≥0∞) (progress : Progressing P f)
    (live : ∀z:State,z.status=.running → f z=0) (value : (SEDLUnits.Rows y → Trial p q) → ℝ≥0∞)
    (final_ : ∀t z, Holding rt t ((primeBase y).card+1) z → potential P f z=value t) :
    ∀ k i, i+k=(primeBase y).card+1 → ∀t s, Holding rt t i s → potential P f s =
      mean (AntStatements.Ch15.sourceSEFProductLaw k (fun _=>acceptedTrial γ α y)) (fun xs=>value (fill t i xs)) := by
  intro k; induction k with
  | zero =>
    intro i full t s hs
    simp only [Nat.add_zero] at full; subst i
    rw [final_ t s hs]
    simp only [fill_nil,mean_const]
  | succ k ih =>
    intro i full t s hs
    let row : SEDLUnits.Rows y := ⟨i,by omega⟩
    rw [SEFCollection.tuple_head]
    apply next_row_law row f progress live _ _ s hs
    intro x good z hz
    rw [ih (i+1) (by omega) _ z hz]
    congr 1
    funext xs
    rw [fill_cons t row]

def trialCost (y w : ℕ) := 40000*((primeBase y).card+1)*(w+1)^3

theorem remaining_time (hq : q∣p-1) (hqs : ¬q^2∣p-1) (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ)
    (F : ℝ≥0∞) (final_ : ∀t z, Holding rt t ((primeBase y).card+1) z → potential P clockValue z≤clockValue z+F) :
    ∀ k i, i+k=(primeBase y).card+1 → ∀t s, Holding rt t i s → potential P clockValue s≤
      clockValue s+(k:ℝ≥0∞)*(16*(trialCost y rt.w : ℝ≥0∞)/smoothDensity (p-1) y)+F := by
  intro k; induction k with
  | zero =>
    intro i full t s hs; simp only [Nat.add_zero] at full; subst i
    simpa using final_ t s hs
  | succ k ih =>
    intro i full t s hs
    let row : SEDLUnits.Rows y := ⟨i,by omega⟩
    choose att facts using fun z (hz : Holding rt t i z)=>Holding.attempt row z hz
    let L : ℝ≥0∞ := trialCost y rt.w
    let each := 16*L/smoothDensity (p-1) y
    have time := word_retry_time γ α y hq hqs hγ hα P rt.no (Holding rt t i) L (k*each+F) att
    have bound : potential P clockValue s≤clockValue s+each+(k*each+F) := by
      apply time _ _ _ s hs
      · intro z hz x bad
        simpa only [updated,dif_neg bad,if_neg bad] using ((facts z hz).2 x).1
      · intro z hz x
        dsimp only [clockValue,L,trialCost]
        exact_mod_cast ((facts z hz).2 x).2
      · intro z hz x good
        rw [←add_assoc]
        apply ih (i+1) (by omega) (updated γ α t row x)
        simpa only [if_pos good] using ((facts z hz).2 x).1
    convert bound using 1
    push_cast
    dsimp only [each,L]
    ring

end ANTLocal.Ch15.SEDLRowPack
