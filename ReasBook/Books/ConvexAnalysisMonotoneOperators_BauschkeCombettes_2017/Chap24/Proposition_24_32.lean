/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_29
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_31

namespace ERealFunction

/-- Proposition 24.32: if `φ ∈ Γ₀(ℝ)` and `0` is a minimizer of `φ`,
then for every `ξ : ℝ`, the proximal point `Prox[φ, hφ] ξ`
lies in the closed interval between `0` and `ξ`;
equivalently, it belongs to the real segment joining `0` and `ξ`. -/
theorem prox_mem_uIcc_zero_self_of_zero_mem_argmin
    {φ : ℝ → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(ℝ))
    (hmin : (0 : ℝ) ∈ Argmin φ.asEReal) (ξ : ℝ) :
    Prox[φ, hφ] ξ ∈ Set.uIcc (0 : ℝ) ξ := by
  rcases
      (exists_eq_proximityOperator_iff_lipschitzWith_one_and_monotone_real (Prox[φ, hφ])).1
        ⟨φ, hφ, rfl⟩ with
    ⟨hLip, hmono⟩
  have hzero_mem : (0 : ℝ) ∈ Function.fixedPoints (Prox[φ, hφ]) := by
    rw [fixedPoints_proximityOperator_eq_argmin_of_mem_gammaZero φ hφ]
    exact hmin
  have hzero : Prox[φ, hφ] 0 = 0 := Function.mem_fixedPoints_iff.mp hzero_mem
  have habs : |Prox[φ, hφ] ξ| ≤ |ξ| := by
    simpa [Real.dist_eq, hzero] using hLip.dist_le_mul 0 ξ
  rcases le_total 0 ξ with hξ | hξ
  · have hnonneg : 0 ≤ Prox[φ, hφ] ξ := by
      simpa [hzero] using hmono hξ
    have hupper : Prox[φ, hφ] ξ ≤ ξ := by
      rw [abs_of_nonneg hnonneg, abs_of_nonneg hξ] at habs
      exact habs
    exact Set.mem_uIcc_of_le hnonneg hupper
  · have hnonpos : Prox[φ, hφ] ξ ≤ 0 := by
      simpa [hzero] using hmono hξ
    have hlower : ξ ≤ Prox[φ, hφ] ξ := by
      rw [abs_of_nonpos hnonpos, abs_of_nonpos hξ] at habs
      linarith
    exact Set.mem_uIcc_of_ge hlower hnonpos

end ERealFunction
