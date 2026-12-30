/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

-- Declarations for this item will be appended below by the statement pipeline.

-- Semantic recall note: the policy-requested semantic Lean search tool `lean_leansearch` was
-- unavailable in this environment (`tool_search` returned no such tool). Local Chapter 9
-- precedent uses `Basis` together with `gramSchmidtBasis`, so this file follows that API.

open InnerProductSpace Module

universe u

noncomputable section Theorem94

variable {n : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram-Schmidt coefficient `mu_{j,k}` of `B j` along the `k`th Gram-Schmidt vector of `B`. -/
def gram_schmidt_coefficient (B : Basis (Fin n) ℝ E) (j k : Fin n) : ℝ :=
  ⟪B j, gramSchmidtBasis B k⟫_ℝ / ‖gramSchmidtBasis B k‖ ^ 2

/-- Condition `(9.4)(i)`: every coefficient below the diagonal in the Gram-Schmidt expansion of
`B` has absolute value at most `1 / 2`. -/
def basis_reduction_condition_i (B : Basis (Fin n) ℝ E) : Prop :=
  ∀ ⦃j k : Fin n⦄, k < j → |gram_schmidt_coefficient B j k| ≤ (1 : ℝ) / 2

/-- Condition (9.4)(ii), p. 354. Clear the denominator in the inequality
on squared norms with coefficient 3/4. -/
def basis_reduction_condition_ii (B : Basis (Fin n) ℝ E) : Prop :=
  ∀ j : Fin (n - 1),
    let jCurrent : Fin n := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
    let jNext : Fin n := ⟨j.1 + 1, Nat.succ_lt_of_lt_pred j.2⟩
    3 * ‖gramSchmidtBasis B jCurrent‖ ^ 2 ≤
      4 * ‖gramSchmidtBasis B jNext +
        (gram_schmidt_coefficient B jNext jCurrent) • gramSchmidtBasis B jCurrent‖ ^ 2

/-- The stronger norm comparison from the earlier transcription.
This is used only for distinguishing the two specifications. -/
def LegacyReduction.conditionII (B : Basis (Fin n) ℝ E) : Prop :=
  ∀ j : Fin (n - 1),
    let jCurrent : Fin n := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
    let jNext : Fin n := ⟨j.1 + 1, Nat.succ_lt_of_lt_pred j.2⟩
    ‖gramSchmidtBasis B jCurrent‖ ≤
      ‖gramSchmidtBasis B jNext +
        (gram_schmidt_coefficient B jNext jCurrent) • gramSchmidtBasis B jCurrent‖

def LegacyReduction.Reduced (B : Basis (Fin n) ℝ E) : Prop :=
  basis_reduction_condition_i B ∧ LegacyReduction.conditionII B

theorem LegacyReduction.to_condition_ii {B : Basis (Fin n) ℝ E}
    (h : LegacyReduction.conditionII B) : basis_reduction_condition_ii B := by
  intro j
  have ht := h j
  dsimp only at ht ⊢
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 4) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht)
      (by norm_num))

/-- A basis is reduced when it satisfies Conditions `(9.4)(i)` and `(9.4)(ii)`. -/
def IsReducedBasis (B : Basis (Fin n) ℝ E) : Prop :=
  basis_reduction_condition_i B ∧ basis_reduction_condition_ii B

namespace IsReducedBasis

/-- A reduced basis satisfies the size-reduction inequalities from Theorem 9.4(i). -/
theorem condition_i
    {B : Basis (Fin n) ℝ E}
    (hB : IsReducedBasis B) :
    basis_reduction_condition_i B :=
  hB.1

/-- A reduced basis satisfies the Step 2 stopping criterion from Theorem 9.4(ii). -/
theorem condition_ii
    {B : Basis (Fin n) ℝ E}
    (hB : IsReducedBasis B) :
    basis_reduction_condition_ii B :=
  hB.2

end IsReducedBasis

/-- A basis is reduced exactly when it satisfies Conditions `(9.4)(i)` and `(9.4)(ii)`. -/
theorem isReducedBasis_iff
    {B : Basis (Fin n) ℝ E} :
    IsReducedBasis B ↔ basis_reduction_condition_i B ∧ basis_reduction_condition_ii B :=
  Iff.rfl

/-- Theorem 9.4. When the basis reduction algorithm terminates, the basis `b^1, ..., b^n` is
reduced. In the formalization, this is the source-facing basis returned at termination, together
with the Step 1 size-reduction condition and the Step 2 stopping inequality established for that
output basis. -/
theorem basis_reduction_algorithm_terminates_with_reduced_basis
    {B : Basis (Fin n) ℝ E}
    (hB_i : basis_reduction_condition_i B)
    (hB_ii : basis_reduction_condition_ii B) :
    IsReducedBasis B :=
  ⟨hB_i, hB_ii⟩

end Theorem94
