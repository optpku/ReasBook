/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.LowDimension

/-! Empty members can coexist with full-dimensional bounded inputs.
A failed ellipsoid search is interpreted as emptiness only on the
stated domain. No nonempty lower-dimensional input is discarded here. -/
namespace EllipsoidCut.Grid
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}

/-- Each part is a semantic condition. The programs need no tag telling
them which of these cases holds. -/
def Covered (P : Set (V n)) :=
  n ≤ 1 ∨ P = ∅ ∨ (Bornology.IsBounded P ∧ (interior P).Nonempty)

lemma empty_opt (hn : 1 < n) (B b H : ℕ) (p : Vec n → Action n)
    (hs : ∀ q, Separates ∅ q (p q)) (c : Vec n) : optimize B b H p c = none := by
  have fail (u : Vec n) : valueFromSeparation B b H p u = none := by
    let t := b + digits B (valueBits H u) u
    have hf := (maximize_spec (B:=B) hn (Set.empty_subset _) t hs u).1
    have he : maximize B t p u = none := by
      cases e : maximize B t p u with
      | none => rfl
      | some y => exact False.elim (hf y e)
    unfold valueFromSeparation solveValue
    unfold t at he
    rw [he]
    rfl
  simp [optimize,readScores,fail]

lemma empty_conversion (hn : 1 < n) {L : ℕ} (r : Parameters)
    (s : LinearSeparationSolver (∅ : Set (V n))) (π : Polynomial ℕ)
    (speed : ∀ q, (s.program.run q).2 ≤ π.eval (L+rationalVector q)) (c : Vec n) :
    (convertPlan r L (.direct s.program) c).1 = none ∧
    (convertPlan r L (.direct s.program) c).2 ≤ fullCost r π n L (rationalVector c) := by
  let H := r.vertex n L
  let B := n+H
  let b := r.radius n L
  let Q := queryLimit n B b H (rationalVector c)
  obtain ⟨he,hc⟩ := batch_spec hn B b H (.direct s.program) c (U:=π.eval (L+Q))
    (fun q hq => (speed q).trans (poly_mono π (Nat.add_le_add_left hq _)))
  exact ⟨he.trans (empty_opt hn _ _ _ _ (fun q => (s.execution q).1) _),
    Nat.add_le_add_left hc _⟩

def optimizeCovered (K e : ℕ) (r : Parameters) (L : ℕ) (p : Plan n) (c : Vec n) : Axis.Result n × ℕ :=
  if n ≤ 1 then
    let a := Axis.low K e L p c
    (a.1,n+3+a.2)
  else
    let a := convertPlan r L (.direct p) c
    let z := match a.1 with
      | some (x,v) => Axis.Result.finite x v
      | none => Axis.Result.empty
    (z,n+3+a.2)

theorem family_forward {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (s : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ K e : ℕ, ∃ r : Parameters, ∃ p : Polynomial ℕ, ∀ i, Covered (P i) → ∀ c : Vec (dim i),
      Axis.Correct (P i) c (optimizeCovered K e r (len i) (s i).program c).1 ∧
      (optimizeCovered K e r (len i) (s i).program c).2 ≤ p.eval (len i+rationalVector c) := by
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨K,e,a,ha⟩ := Axis.low_uniform h s π speed
  obtain ⟨r,b,hb⟩ := family_optimization h s π speed
  obtain ⟨v,hv⟩ := full_polynomial (ι:=Σ i, Vec (dim i)) r π (dim:=fun z => dim z.1)
    (len:=fun z => len z.1) (bits:=fun z => rationalVector z.2) (fun z => (hd z.1).1)
  refine ⟨K,e,r,Polynomial.X+3+(a+b+v),fun i hi c => ?_⟩
  have hn := (hd i).1
  simp only [optimizeCovered,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
  split
  · rename_i hdim
    obtain ⟨ok,hc⟩ := ha i hdim c
    exact ⟨ok,by omega⟩
  · rename_i hdim
    rcases hi.resolve_left hdim with he|⟨hB,hI⟩
    · have aux {P : Set (V (dim i))} (s' : LinearSeparationSolver P) (hp : P = ∅)
          (sp : ∀ q, (s'.program.run q).2 ≤ π.eval (len i+rationalVector q)) :
          (convertPlan r (len i) (.direct s'.program) c).1 = none ∧
          (convertPlan r (len i) (.direct s'.program) c).2 ≤ v.eval (len i+rationalVector c) := by
        subst P
        have f := empty_conversion (lt_of_not_ge hdim) r s' π sp c
        exact ⟨f.1,f.2.trans (hv ⟨i,c⟩)⟩
      obtain ⟨f,hc⟩ := aux (s i) he (speed i)
      rw [f]
      exact ⟨he,by omega⟩
    · obtain ⟨x,f,ho,hc⟩ := hb i (lt_of_not_ge hdim) hB hI c
      rw [f]
      exact ⟨⟨ho,rfl⟩,by omega⟩

def separateCovered (r t : Parameters) (L : ℕ) (p : Plan n) (q : Vec n) :=
  let a := p.run 0
  let w := 2*n+a.2+2
  match a.1.1 with
  | .infeasible => (Action.cut 0 (-1),w+2*n+3)
  | _ =>
    let z := Frame.dispatch r t L p q
    (z.1,w+z.2)

lemma empty_iff {P : Set (V n)} (s : LinearOptimizationSolver P) :
    (s.program.run 0).1.1 = .infeasible ↔ P = ∅ := by
  have hs := (s.execution 0).1
  cases e : (s.program.run 0).1.1 <;> rw [e] at hs
  case infeasible => exact iff_of_true rfl hs
  case vertex x => exact iff_of_false (by simp) (Set.nonempty_iff_ne_empty.mp ⟨_,hs.1⟩)
  case unbounded =>
    obtain ⟨x,hx,_⟩ := hs 0
    exact iff_of_false (by simp) (Set.nonempty_iff_ne_empty.mp ⟨x,hx⟩)
  all_goals contradiction

theorem family_backward {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (s : ∀ i, LinearOptimizationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r t : Parameters, ∃ p : Polynomial ℕ, ∀ i, Covered (P i) → ∀ q : Vec (dim i),
      Separates (P i) q (separateCovered r t (len i) (s i).program q).1 ∧
      (separateCovered r t (len i) (s i).program q).2 ≤ p.eval (len i+rationalVector q) := by
  obtain ⟨r,t,a,ha⟩ := Frame.family_reverse h s π speed
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  refine ⟨r,t,4*Polynomial.X+π.comp (Polynomial.X+2*Polynomial.X)+5+a,fun i hi q => ?_⟩
  have hn := (hd i).1
  have hz : rationalVector (0:Vec (dim i)) ≤ 2*dim i := by
    rw [Nat.mul_comm]
    exact vec_le fun _ => by change rational 0 ≤ 2; decide
  have hu := (speed i 0).trans (poly_mono π (show len i+rationalVector (0:Vec (dim i)) ≤
    len i+rationalVector q+2*(len i+rationalVector q) by omega))
  simp only [separateCovered,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_comp]
  by_cases he : P i = ∅
  · rw [(empty_iff (s i)).mpr he]
    exact ⟨⟨fun z h => False.elim (by rw [he] at h; exact h),by simp [realVec,dotProduct]⟩,by dsimp only; omega⟩
  · have hs : dim i ≤ 1 ∨ (Bornology.IsBounded (P i) ∧ (interior (P i)).Nonempty) :=
      hi.imp_right (fun h => h.resolve_left he)
    obtain ⟨ok,hc⟩ := ha i hs q
    have ne := mt (empty_iff (s i)).mp he
    cases e : ((s i).program.run 0).1.1 <;> first | exact False.elim (ne e) | exact ⟨ok,by dsimp only; omega⟩

/-- The richer output refines the original flag interface. -/
def Axis.Result.action : Axis.Result n → Action n
  | .empty => .infeasible
  | .finite x _ => .vertex x
  | .ray _ _ => .unbounded

lemma Axis.Correct.implies_optimizes {P : Set (V n)} {c : Vec n} {z : Axis.Result n}
    (h : Axis.Correct P c z) : Optimizes P c z.action := by
  cases z with
  | empty => exact h
  | finite _ _ => exact h.1
  | «ray» x d =>
    obtain ⟨hx,hd,hr⟩ := h
    intro M
    let a := realVec c ⬝ᵥ realVec x
    let b := realVec c ⬝ᵥ realVec d
    let t := max 0 (((M:ℝ)-a)/b)
    refine ⟨_,hr (realVec x) hx t (le_max_left _ _),?_⟩
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ hd).mp (le_max_right (0:ℝ) (((M:ℝ)-a)/b)))

end EllipsoidCut.Grid
