/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.FDeriv.Estimates

section Theorem125

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuously differentiable self-map on an open convex set with
Lipschitz Fréchet derivative has local bi-Lipschitz bounds near a point whose
derivative is represented by the continuous linear equivalence `A`. This is the
explicit-equivalence form of `exists_localBiLipschitzBounds_of_fderiv_isInvertible`. -/
theorem exists_localBiLipschitzBounds_of_fderiv_equiv
    (D : Set E)
    (F : E → E)
    (x : E)
    (γ : NNReal)
    (A : E ≃L[ℝ] E)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hcont : ContDiffOn ℝ 1 F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hA : fderiv ℝ F x = (A : E →L[ℝ] E)) :
    ∃ ε α β : ℝ, LocalBiLipschitzBounds D F x ε α β := by
  have hInv : (fderiv ℝ F x).IsInvertible := by
    rw [hA]
    exact ContinuousLinearMap.isInvertible_equiv
  exact exists_localBiLipschitzBounds_of_fderiv_isInvertible D F x γ
    hD_open hD_convex hx hcont hLip hInv

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_25.lean
The derivative at the base point is given by a continuous linear equivalence.
The shared formulation uses `ContinuousLinearMap.IsInvertible` for the same hypothesis.
-/
#check (_root_.exists_localBiLipschitzBounds_of_fderiv_equiv :
  ∀ (D : Set E) (F : E → E) (x : E) (γ : NNReal) (A : E ≃L[ℝ] E),
    IsOpen D → Convex ℝ D → x ∈ D → ContDiffOn ℝ 1 F D →
    LipschitzOnWith γ (fderiv ℝ F) D → fderiv ℝ F x = (A : E →L[ℝ] E) →
    ∃ ε α β : ℝ, LocalBiLipschitzBounds D F x ε α β)

end Theorem125
