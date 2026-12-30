/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Tactic.Recall
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_1.ch10_sec10_1_proposition_10_2

/- Retain the original embedding-based interface. The exercise below also
uses the book’s quadratic form and principal submatrices indexed by sets. -/

/-- Exercise 10.2. Proposition 10.2 is already available in the canonical owner file through the
two standard positive-semidefinite matrix equivalences recalled below. -/
theorem Exercise10_2RecallSurface
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    (A.PosSemidef ↔
      ∃ d : ℕ, d ≤ n ∧ ∃ U : Matrix (Fin d) (Fin n) ℝ, A = U.transpose * U) ∧
      (A.PosSemidef ↔ ∀ ⦃d : ℕ⦄ (e : Fin d ↪ Fin n), 0 ≤ (A.submatrix e e).det) := by
  constructor
  · -- The first recalled equivalence is imported directly from the Proposition 10.2 owner file.
    simpa using posSemidef_iff_exists_transpose_mul_self A
  · -- The symmetric principal-minor criterion is likewise available without a local reproving step.
    simpa using symmetric_posSemidef_iff_nonneg_det_principal_submatrix A hA

recall posSemidef_iff_exists_transpose_mul_self
recall symmetric_posSemidef_iff_nonneg_det_principal_submatrix

open scoped Matrix Classical

namespace Exercise102

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- On real symmetric matrices the definition on p. 389 agrees with
Mathlib's positive semidefiniteness predicate. -/
theorem quadratic (hA : A.IsSymm) :
    (∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) ↔ A.PosSemidef := by
  have h : A.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp [h]

/-- Fix the index set before choosing its enumeration, so both determinants
use the same finite structure on the subtype. -/
theorem reindex (I : Set (Fin n)) {d : ℕ} (f : Fin d ≃ I) :
    (A.submatrix (fun i => (f i).val) (fun i => (f i).val)).det =
      (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det :=
  Matrix.det_submatrix_equiv_self f (A.submatrix Subtype.val Subtype.val)

/-- Reindex both rows and columns by the same bijection onto the image of e.
This also covers the empty principal submatrix. -/
theorem principal :
    (∀ I : Set (Fin n), 0 ≤ (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det) ↔
    (∀ ⦃d : ℕ⦄ (e : Fin d ↪ Fin n), 0 ≤ (A.submatrix e e).det) := by
  constructor
  · intro h d e
    let f := Equiv.ofInjective e e.injective
    have hi := h (Set.range e)
    rw [← reindex A (Set.range e) f] at hi
    exact hi
  · intro h I
    let f := (Fintype.equivFin I).symm
    let e : Fin (Fintype.card I) ↪ Fin n :=
      ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective⟩
    rw [← reindex A I f]
    exact h e

end Exercise102

/-- Exercise 10.2, Proposition 10.2 (i)–(iii). Each pair is stated in both
directions, with only the symmetry assumption of the proposition. -/
theorem exercise_10_2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    let q := ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)
    let g := ∃ d : ℕ, d ≤ n ∧ ∃ U : Matrix (Fin d) (Fin n) ℝ, A = Uᵀ * U
    let p := ∀ I : Set (Fin n), 0 ≤ (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det
    (q ↔ g) ∧ (q ↔ p) ∧ (g ↔ p) := by
  obtain ⟨hg, hp⟩ := Exercise10_2RecallSurface A hA
  have hq := Exercise102.quadratic A hA
  have hs := hp.trans (Exercise102.principal A).symm
  exact ⟨hq.trans hg, hq.trans hs, hg.symm.trans hs⟩
