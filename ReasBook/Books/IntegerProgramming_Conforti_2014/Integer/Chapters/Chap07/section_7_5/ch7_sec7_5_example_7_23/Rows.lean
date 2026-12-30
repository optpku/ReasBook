/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Minimum
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26

namespace Subtour723
open FixedQuery EncodingSize
open scoped Matrix
variable {n m : ℕ}

abbrev Row (m : ℕ) := (Fin m → ℚ) × ℚ
def Holds (r : Row m) (z : Fin m → ℝ) := realVec r.1 ⬝ᵥ z ≤ (r.2 : ℝ)
def Small (r : Row m) := rationalVector r.1 ≤ m*4 ∧ rational r.2 ≤ 4

def inc (E : Edges n m) (v : Fin n) : Mask m :=
  fun i => decide (v = (E i).1 ∨ v = (E i).2)

def nonnegRow (i : Fin m) : Row m := (-coeff (single i),0)
def upperRow (i : Fin m) : Row m := (coeff (single i),1)
def lo (a : Mask m) : Row m := (-coeff a,-2)
def hi (a : Mask m) : Row m := (coeff a,2)
def initial (E : Edges n m) : List (Row m) :=
  (List.finRange m).map nonnegRow ++
  (List.finRange m).map upperRow ++
  (List.finRange n).map (fun v => lo (inc E v)) ++
  (List.finRange n).map (fun v => hi (inc E v))

def total (a : Mask m) (z : Fin m → ℝ) := realVec (coeff a) ⬝ᵥ z

lemma total_eq (a : Mask m) (z : Fin m → ℝ) :
    total a z = ∑ i, if a i then z i else 0 := by
  simp [total,realVec,dotProduct,coeff,apply_ite Rat.cast,ite_mul]

lemma total_cast (a : Mask m) (q : Fin m → ℚ) :
    total a (realVec q) = (weight q a : ℝ) := (cast_dot (coeff a) q).symm

lemma holds_lo (a : Mask m) (z : Fin m → ℝ) : Holds (lo a) z ↔ 2 ≤ total a z := by
  have h : realVec (-coeff a) = -realVec (coeff a) := by ext; simp [realVec]
  simp [Holds,lo,h,neg_dotProduct,total]

lemma holds_hi (a : Mask m) (z : Fin m → ℝ) : Holds (hi a) z ↔ total a z ≤ 2 := by
  simp [Holds,hi,total]

lemma holds_nonneg (i : Fin m) (z : Fin m → ℝ) : Holds (nonnegRow i) z ↔ 0 ≤ z i := by
  have h : realVec (-coeff (single i)) = -realVec (coeff (single i)) := by ext; simp [realVec]
  have h' : total (single i) z = z i := by simp [total_eq,single]
  unfold total at h'
  simp [Holds,nonnegRow,h,neg_dotProduct,h']

lemma holds_upper (i : Fin m) (z : Fin m → ℝ) : Holds (upperRow i) z ↔ z i ≤ 1 := by
  have h : total (single i) z = z i := by simp [total_eq,single]
  unfold total at h
  simp [Holds,upperRow,h]

lemma initial_iff (E : Edges n m) (z : Fin m → ℝ) :
    (∀ r ∈ initial E, Holds r z) ↔ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ v, total (inc E v) z = 2) := by
  simp only [initial,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,
    forall_const,holds_hi,holds_lo,holds_nonneg,holds_upper]
  exact ⟨fun h => ⟨fun i => ⟨h.1.1.1 i,h.1.1.2 i⟩,fun v => le_antisymm (h.2 v) (h.1.2 v)⟩,
    fun h => ⟨⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,fun v => (h.2 v).ge⟩,fun v => (h.2 v).le⟩⟩

lemma neg_size (a : Mask m) : rationalVector (-coeff a) ≤ m*4 := by
  simpa [rationalVector,rational] using coeff_size a

lemma small_lo (a : Mask m) : Small (lo a) := ⟨neg_size a,by change rational (-2) ≤ 4; decide⟩

lemma initial_small (E : Edges n m) : ∀ r ∈ initial E, Small r := by
  simp only [initial,List.forall_mem_append,List.forall_mem_map]
  exact ⟨⟨⟨fun i _ => ⟨neg_size _,by change rational 0 ≤ 4; decide⟩,
    fun i _ => ⟨coeff_size _,by change rational 1 ≤ 4; decide⟩⟩,
    fun _ _ => small_lo _⟩,fun _ _ => ⟨coeff_size _,by change rational 2 ≤ 4; decide⟩⟩

/-- Only local rows and, later, one computed cut are tested by this interpreter. -/
def tests : List (Row m) → Plan m
  | [] => .emit .inside
  | r::rs => addRow r.1 r.2 (tests rs)

def checkRows (q : Fin m → ℚ) (rs : List (Row m)) :=
  let a := (tests rs).run q
  (a.1.1,a.2)

lemma tests_spec {P : Set (Fin m → ℝ)} (q : Fin m → ℚ) (rs : List (Row m))
    (valid : ∀ r ∈ rs, ∀ z ∈ P, Holds r z)
    (complete : (∀ r ∈ rs, Holds r (realVec q)) → realVec q ∈ P) :
    Separates P q (checkRows q rs).1 := by
  simp only [checkRows,Plan.run_correct]
  induction rs with
  | nil => exact complete (by simp)
  | cons r rs ih =>
    simp only [tests,addRow,Plan.eval]
    split
    next h =>
      refine ⟨valid r (by simp),?_⟩
      rw [dotProduct_comm,← cast_dot]
      exact_mod_cast h
    next h =>
      apply ih (fun r hr => valid r (List.mem_cons_of_mem _ hr))
      intro hh
      apply complete
      rw [List.forall_mem_cons]
      refine ⟨?_,hh⟩
      unfold Holds
      rw [dotProduct_comm,← cast_dot]
      exact_mod_cast le_of_not_gt h

lemma tests_cost (q : Fin m → ℚ) (rs : List (Row m)) (hs : ∀ r ∈ rs, Small r) :
    (checkRows q rs).2 ≤ 1 + rs.length * rowOverhead (rationalVector q + m*4 + 4) := by
  change ((tests rs).run q).2 ≤ _
  induction rs with
  | nil => simp [tests,Plan.run,Action.write]
  | cons r rs ih =>
    obtain ⟨ha,hb⟩ := hs r (by simp)
    have h := Nat.add_le_add (Nat.add_le_add le_rfl ha : rationalVector q + _ ≤ _) hb
    have hc : rowOverhead (rationalVector q + rationalVector r.1 + rational r.2) ≤
        rowOverhead (rationalVector q + m*4 + 4) := by
      unfold rowOverhead
      apply Nat.add_le_add _ (Nat.add_le_add le_rfl h)
      apply Nat.add_le_add _ le_rfl
      exact Nat.add_le_add (QueryBits.bound_mono h) (QueryBits.bound_mono
        (Nat.add_le_add h (Nat.add_le_add (Nat.mul_le_mul_left 2 h) le_rfl)))
    rw [tests,List.length_cons,Nat.succ_mul]
    apply (addRow_cost _ _ _ _).trans
    have ht := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    omega

lemma tests_written (q : Fin m → ℚ) (rs : List (Row m)) {a : Fin m → ℚ} {b : ℚ}
    (h : (checkRows q rs).1 = .cut a b) :
    rationalVector a ≤ (checkRows q rs).2 := by
  simp only [checkRows] at h ⊢
  induction rs with
  | nil => simp [tests,Plan.run,Action.write] at h
  | cons r rs ih =>
    simp only [tests,addRow,Plan.run] at h ⊢
    split at h
    next ht =>
      rw [if_pos ht]
      simp only [Action.write,Action.cut.injEq] at h ⊢
      rw [h.1]
      omega
    next ht =>
      rw [if_neg ht]
      exact (ih h).trans (Nat.le_add_left _ _)

end Subtour723
