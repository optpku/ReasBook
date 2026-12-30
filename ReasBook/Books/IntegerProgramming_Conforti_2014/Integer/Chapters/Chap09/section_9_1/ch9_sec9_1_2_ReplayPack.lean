/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReplayWords

namespace FlatnessBits.ReplayPack
open Binary LiftPath ReplayWords WideRows
variable {n k : ℕ}

/-- Make the right stack from the input itself. Each copy is materialized
by the queue concatenation machine, and all sizes below are specifications. -/
def markers (xs : Bits) : ℕ → Bits × ℕ
  | 0 => RoutineRun.attach [] []
  | j+1 =>
    let t := markers xs j
    WireJoin.left xs t.1 [] t.2

theorem marker_cost (xs : Bits) (j : ℕ) :
    (markers xs j).1.length = j*xs.length ∧
    (markers xs j).2 = j*(j+1)*xs.length+3*j+2 := by
  induction j with
  | zero => simp [markers,RoutineRun.attached]
  | succ j ih =>
    simp only [markers,WireJoin.result,List.reverse_nil,List.nil_append,List.length_append,ih.1,ih.2]
    constructor <;> ring

def Good (zs : Fin n → Bits) := ∀ i, TotalRun.Halts SignedOutput.code (zs i)

def write : (n : ℕ) → (zs : Fin n → Bits) → Good zs → Bits × ℕ
  | 0,_,_ => RoutineRun.attach [] []
  | n+1,zs,h =>
    let a := TotalRun.run SignedOutput.code (zs 0) (h 0)
    let b := write n (Fin.tail zs) (fun i ↦ h i.succ)
    WireJoin.left a.1 b.1 [] (a.2+b.2)

theorem good (r : Bits) (z : Fin n → ℤ) (h : EncodingSize.integerVector z ≤ r.length) :
    Good (words r z) := by
  intro i
  obtain ⟨t,ht⟩ := SignedOutput.execution r.length (z i) ((RestoreSize.entry_size z i).trans h)
  exact ⟨_,_,_,ht⟩

theorem written (r : Bits) (z : Fin n → ℤ) (h : EncodingSize.integerVector z ≤ r.length)
    (hw : Good (words r z)) :
    ∃ t, write n (words r z) hw = (vector z,t) ∧
      t ≤ n*(SignedOutput.fuel r.length + (4*r.length+3))+2 := by
  induction n with
  | zero => exact ⟨2,by simp [write,RoutineRun.attached,vector],by simp⟩
  | succ n ih =>
    have e : EncodingSize.integerVector z =
        EncodingSize.integer (z 0) + EncodingSize.integerVector (Fin.tail z) :=
      Fin.sum_univ_succ _
    obtain ⟨u,hu,bu⟩ := ih (Fin.tail z) (by omega) (fun i ↦ hw i.succ)
    obtain ⟨t,ht⟩ := SignedOutput.execution r.length (z 0) (by omega)
    have bt := (cost_bounds ht).2.1
    have vs : vector z = integer (z 0) ++ vector (Fin.tail z) := by
      rw [vector,List.ofFn_succ,List.flatMap_cons]; rfl
    have bound := RestoreSize.vector_bits z
    rw [vs,List.length_append] at bound
    have eq : Fin.tail (words r z) = words r (Fin.tail z) := rfl
    refine ⟨t+u+2*((integer (z 0)).length+(vector (Fin.tail z)).length)+3,?_,?_⟩
    · rw [write,vs]
      have a : TotalRun.run SignedOutput.code (words r z 0) (hw 0) = (integer (z 0),t) :=
        TotalRun.agrees _ ht
      simp only [a,eq,hu,WireJoin.result,List.reverse_nil,List.nil_append]
    · rw [Nat.succ_mul n]
      omega

def data (k n : ℕ) (xs : Bits) : Option ((Fin n → Bits) × ℕ) := do
  let (r,t) := markers xs n.factorial
  let (z,tail,u) ← ReplayWords.read k r n xs
  let v ← TagReader.finish tail
  return (z,t+u+v)

def Valid (k n : ℕ) (xs : Bits) :=
  ∃ (p : LiftPath.Path k n) (z : Fin k → ℤ), xs = input p z

theorem fits (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    EncodingSize.integerVector (p.apply z) ≤ n.factorial*size p z := by
  obtain ⟨w,_,hp,hb,he,_⟩ := p.exact z
  have hh := hb.size
  rw [he,hp] at hh
  exact hh

theorem execute (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    let a := markers (input p z) n.factorial
    data k n (input p z) = some (words a.1 (p.apply z),a.2+cost a.1 z p+2) ∧
    EncodingSize.integerVector (p.apply z) ≤ a.1.length := by
  let a := markers (input p z) n.factorial
  have hm : a.1.length = n.factorial*(2*size p z) := by
    rw [← ReplayWords.length];exact (marker_cost _ _).1
  have hr : size p z ≤ a.1.length := by
    rw [hm]
    exact (show size p z ≤ 2*size p z by omega).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n))
  have he := execution p z a.1 [] hr
  rw [List.append_nil] at he
  constructor
  · change (do
      let (v,tail,t) ← ReplayWords.read k a.1 n (input p z)
      let u ← TagReader.finish tail
      return (v,a.2+t+u)) = _
    rw [he]
    rfl
  · apply (fits p z).trans
    change _ ≤ a.1.length
    rw [hm]
    exact Nat.mul_le_mul_left _ (by omega)

theorem produced {xs : Bits} (h : Valid k n xs) : (data k n xs).isSome := by
  obtain ⟨p,z,rfl⟩ := h
  rw [(execute p z).1];rfl

def fetch (k n : ℕ) (xs : Bits) (h : Valid k n xs) :=
  (data k n xs).get (produced h)

theorem fetched (p : LiftPath.Path k n) (z : Fin k → ℤ) (h : Valid k n (input p z)) :
    let a := markers (input p z) n.factorial
    fetch k n (input p z) h = (words a.1 (p.apply z),a.2+cost a.1 z p+2) :=
  Option.get_of_eq_some _ (execute p z).1

theorem legal {xs : Bits} (h : Valid k n xs) : Good (fetch k n xs h).1 := by
  obtain ⟨p,z,rfl⟩ := h
  rw [fetched]
  exact good _ _ (execute p z).2

def run (k n : ℕ) (xs : Bits) (h : Valid k n xs) : Bits × ℕ :=
  let a := fetch k n xs h
  let b := write n a.1 (legal h)
  (b.1,a.2+b.2)

open Polynomial

noncomputable def budget (n : ℕ) : Polynomial ℕ :=
  let q := C n.factorial * X
  C (n.factorial*(n.factorial+1))*X + C (3*n.factorial+2) +
    ((2*q+4)*X+C n*(C n*(C n*(8*q^2+11*q+3))))+2+
    (C n*(SignedOutput.bound.comp q+(4*q+3))+2)

theorem certified (p : LiftPath.Path k n) (z : Fin k → ℤ)
    (h : Valid k n (input p z)) :
    ∃ t, run k n (input p z) h = (vector (p.apply z),t) ∧
      (vector (p.apply z)).length < t ∧ t ≤ (budget n).eval (input p z).length := by
  let xs := input p z
  let a := markers xs n.factorial
  have hm : a.1.length = n.factorial*xs.length ∧
      a.2 = n.factorial*(n.factorial+1)*xs.length+3*n.factorial+2 := marker_cost _ _
  have hw := (execute p z).2
  obtain ⟨u,hu,bu⟩ := written a.1 _ hw (good _ _ hw)
  refine ⟨a.2+cost a.1 z p+2+u,?_,?_,?_⟩
  · have lift : ∀ b : (Fin n → Bits) × ℕ,
        b = (words a.1 (p.apply z),a.2+cost a.1 z p+2) →
        ∀ hb : Good b.1, ((write n b.1 hb).1,b.2+(write n b.1 hb).2) =
          (vector (p.apply z),a.2+cost a.1 z p+2+u) := by
      intro b he; subst b; intro hb
      simp only [hu]
    exact lift _ (fetched p z h) (legal h)
  · rw [RestoreSize.vector_bits]
    change EncodingSize.integerVector (p.apply z) ≤ a.1.length at hw
    have ev : 2*a.1.length ≤ a.2 := by
      rw [hm.1,hm.2,Nat.mul_add n.factorial n.factorial,Nat.mul_one,Nat.add_mul]
      have e := Nat.le_mul_of_pos_left (n.factorial*xs.length) (Nat.factorial_pos n)
      rw [← Nat.mul_assoc] at e
      omega
    omega
  · have hc := bound p z a.1
    have hs : size p z ≤ xs.length := by unfold xs;rw [ReplayWords.length];omega
    have ht := Nat.mul_le_mul_left (2*a.1.length+4) hs
    have he : (budget n).eval xs.length =
        a.2 + ((2*a.1.length+4)*xs.length+n*(n*(n*termCost a.1.length)))+2+
        (n*(SignedOutput.fuel a.1.length+(4*a.1.length+3))+2) := by
      simp only [budget,eval_add,eval_mul,eval_X,eval_C,eval_comp,eval_pow,eval_ofNat,
        SignedOutput.bound_eval,termCost_eq,hm.1,hm.2,Nat.add_assoc]
    rw [he]
    omega

end FlatnessBits.ReplayPack
