/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrontierFinish
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectedLayers

/-! Retain exactly the integer images of nonempty children, including the
substitutions accumulated by the descent inside each child. -/
namespace FlatnessBits.LayerImages
open LiftPath BranchSearch FrontierFinish
open LayerBatch (Record mass)
variable {m n : ℕ}

def ready (rs : List (Residual (n + 1))) := ∀ r ∈ rs, r.ready ∧ r.s.n ≤ n

def prepend (a : Answer (n + 1)) (rs : List (Residual (n + 1))) :=
  match a with
  | none => rs
  | some r => r :: rs

theorem prepend_amount (a : Answer (n + 1)) (rs : List (Residual (n + 1))) :
    amount (prepend a rs) = size a + amount rs := by
  cases a <;> simp [amount, prepend, size]

theorem prepend_ready {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {a : Answer n}
    (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (o : Fin (n + 1) → ℤ)
    {rs : List (Residual (n + 1))} (ha : Valid A b a) (hr : ready rs) :
    ready (prepend (push D o a) rs) := by
  cases a with
  | none => exact hr
  | some r =>
    change ready (r.push D o :: rs)
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · subst z
      exact ⟨ha.1, r.path.dimension⟩
    · exact hr z h

theorem prepend_region {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {a : Answer n}
    (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (o : Fin (n + 1) → ℤ)
    (rs : List (Residual (n + 1))) (ha : Valid A b a) :
    region (prepend (push D o a) rs) = restore D o '' points A b ∪ region rs := by
  cases a with
  | none =>
    have he : points A b = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun x hx ↦ ha (contains_integral_point_iff.mpr ⟨x, hx⟩)
    rw [he, Set.image_empty, Set.empty_union]
    rfl
  | some r =>
    change region (r.push D o :: rs) = _
    rw [ha.2]
    have he : (r.push D o).image = restore D o '' r.image := by
      rw [Residual.image, Residual.image, Set.image_image]
      rfl
    simp only [region, List.mem_cons, Set.iUnion_iUnion_eq_or_left, he]

theorem tail_size (c : Cut n) : RestoreSize.matrixSize c.D ≤ RestoreSize.matrixSize c.T := by
  unfold RestoreSize.matrixSize
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [EncodingSize.integerVector_eq_sum, EncodingSize.integerVector_eq_sum, Fin.sum_univ_succ]
  exact Nat.le_add_left _ _

theorem count (ys : List (Record n)) : ys.length ≤ mass ys := by
  induction ys with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [List.length_cons, mass, EncodingSize.integer_eq]
    omega

end FlatnessBits.LayerImages
