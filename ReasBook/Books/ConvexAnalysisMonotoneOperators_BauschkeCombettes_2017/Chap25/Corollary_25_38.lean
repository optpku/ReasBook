/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap25.Proposition_25_37

open scoped ContinuousLinearMap InnerProductSpace

universe u

variable {𝓗 : Type u}
variable [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
variable [FiniteDimensional ℝ 𝓗]
variable (C D : Submodule ℝ 𝓗)

local notation "P_C" => C.starProjection
local notation "P_D" => D.starProjection

/-- Corollary 25.38 (Anderson--Duffin): in a finite-dimensional real Hilbert space, the orthogonal
projection onto `C ∩ D` is `2 P_C (P_C + P_D)⁺ P_D`. -/
theorem anderson_duffin_inf_starProjection_eq
    :
    let Cc : ClosedSubmodule ℝ 𝓗 := ⟨C, Submodule.closed_of_finiteDimensional C⟩
    let Dc : ClosedSubmodule ℝ 𝓗 := ⟨D, Submodule.closed_of_finiteDimensional D⟩
    (C ⊓ D).starProjection =
      (2 : ℝ) •
        ((P_C).comp
          (((P_C + P_D)⁺[
            (isClosed_range_starProjection_add_starProjection_of_isClosed_sup
              Cc Dc
              (Submodule.closed_of_finiteDimensional (C ⊔ D)))]).comp P_D)) := by
  let Cc : ClosedSubmodule ℝ 𝓗 := ⟨C, Submodule.closed_of_finiteDimensional C⟩
  let Dc : ClosedSubmodule ℝ 𝓗 := ⟨D, Submodule.closed_of_finiteDimensional D⟩
  simpa using
    (inf_starProjection_eq_double_comp_moorePenroseInverseOperator_comp_of_isClosed_sup
      Cc Dc
      (Submodule.closed_of_finiteDimensional (C ⊔ D)))
