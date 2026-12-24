/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_4.DiagonalGeometry
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_4.Projection
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_4.OperatorWitness

open scoped BigOperators InnerProductSpace Pointwise Set SetValuedOperator
open SetValuedOperator

universe u

noncomputable section

section Proposition264

variable {m : ℕ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "ProductSpace" => lp (fun _ : Fin m ↦ H) 2
local notation "DiagonalSet" =>
  (((diagonalSubmodule : Submodule ℝ ProductSpace) : Set ProductSpace))
namespace SetValuedOperator

/-- Proposition 26.4: clause (8) says that a point `x` solves `0 ∈ ∑ i, A i x` exactly when some
element of the orthogonal complement of the diagonal belongs to `A(j x)`. -/
theorem mem_zeros_sum_iff_exists_mem_familyOperator_diagonalPoint
    (A : Fin m → SetValuedOperator H H) (x : H) :
    x ∈ (∑ i, A i).zeros ↔
      ∃ u ∈ (((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ : Submodule ℝ ProductSpace)),
        u ∈ familyOperator A (diagonalPoint x) := by
  -- Clause (viii) now closes directly from the support-file witness theorem and
  -- the orthogonal/sum-zero bridge, without reopening any normal-cone transport.
  rw [mem_zeros_sum_iff_exists_coordinateWitness]
  constructor
  · rintro ⟨u, hu, hsum⟩
    have huSumZero : u ∈ sumZeroSubmodule := by
      simpa [sumZeroSubmodule] using hsum
    refine ⟨u, ?_, ?_⟩
    · simpa [diagonalSubmodule_orthogonal_eq_sumZeroSubmodule] using huSumZero
    · rw [mem_familyOperator_iff]
      intro i
      simpa using hu i
  · rintro ⟨u, huOrth, huFamily⟩
    refine ⟨u, ?_, ?_⟩
    · have hu := (mem_familyOperator_iff A (diagonalPoint x) u).1 huFamily
      intro i
      simpa using hu i
    · have huSumZero : u ∈ sumZeroSubmodule := by
        simpa [diagonalSubmodule_orthogonal_eq_sumZeroSubmodule] using huOrth
      simpa [sumZeroSubmodule] using huSumZero

/-- Clause (7) of Proposition 26.4: the diagonal image of the zero set of the operator sum
`∑ i, A i` coincides with the zero set of the product-space operator `N_D + A`. -/
theorem diagonalPoint_image_zeros_sum_eq_zeros_normalCone_add_familyOperator
    (A : Fin m → SetValuedOperator H H) :
    diagonalPoint '' (∑ i, A i).zeros =
      (N[DiagonalSet] +
        familyOperator A).zeros := by
  -- Reduce clause (7) to clause (8) plus the normal-cone description of the diagonal submodule.
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetValuedOperator.mem_zeros_iff]
    change (0 : ProductSpace) ∈
      N[DiagonalSet] (diagonalPoint x) + familyOperator A (diagonalPoint x)
    rcases (mem_zeros_sum_iff_exists_mem_familyOperator_diagonalPoint A x).1 hx with
      ⟨u, huOrth, huA⟩
    rw [normalCone_diagonalSubmodule_eq_orthogonal_or_empty]
    rw [if_pos (diagonalPoint_mem_diagonalSubmodule (m := m) (H := H) x)]
    rw [Set.mem_add]
    refine ⟨-u, ?_, u, huA, by simp⟩
    simpa using
      ((((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ :
          Submodule ℝ ProductSpace)).neg_mem huOrth)
  · intro hz
    rw [SetValuedOperator.mem_zeros_iff] at hz
    change (0 : ProductSpace) ∈ N[DiagonalSet] z + familyOperator A z at hz
    rw [Set.mem_add] at hz
    rcases hz with ⟨v, hvN, u, huA, hvu⟩
    have hzDiag : z ∈ (diagonalSubmodule : Submodule ℝ ProductSpace) := by
      by_contra hzNot
      rw [normalCone_diagonalSubmodule_eq_orthogonal_or_empty] at hvN
      simp [hzNot] at hvN
    rcases exists_eq_diagonalPoint_of_mem_diagonalSubmodule (m := m) (H := H) z hzDiag with
      ⟨x, rfl⟩
    have hvOrth :
        v ∈ (((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ :
          Submodule ℝ ProductSpace)) := by
      rw [normalCone_diagonalSubmodule_eq_orthogonal_or_empty] at hvN
      simpa [diagonalPoint_mem_diagonalSubmodule] using hvN
    have hu_eq : u = -v := by
      exact eq_neg_of_add_eq_zero_right hvu
    have huOrth :
        u ∈ (((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ :
          Submodule ℝ ProductSpace)) := by
      simpa [hu_eq] using
        ((((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ :
            Submodule ℝ ProductSpace)).neg_mem hvOrth)
    have hx : x ∈ (∑ i, A i).zeros := by
      refine (mem_zeros_sum_iff_exists_mem_familyOperator_diagonalPoint A x).2 ?_
      refine ⟨u, huOrth, ?_⟩
      simpa using huA
    exact ⟨x, hx, rfl⟩

end SetValuedOperator

end Proposition264
