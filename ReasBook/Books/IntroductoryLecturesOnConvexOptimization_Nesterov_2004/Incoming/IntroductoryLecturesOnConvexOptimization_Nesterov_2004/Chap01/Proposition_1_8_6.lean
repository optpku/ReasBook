/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_8_4
import ReasLib.Analysis.Calculus.Gradient.Weighted

open scoped Gradient

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_8_6.lean
Proposition 1.8.6 (1). The coordinate equivalence keeps each vector's coordinates and
changes the inner product to the one induced by the positive definite matrix `A`.
Transporting the intrinsic weighted gradient back to Euclidean coordinates gives `A⁻¹`
applied to the Euclidean gradient of the coordinate pullback. -/
#check (_root_.Matrix.PosDef.gradient_eq_inverse_gradient :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (f : Matrix.PosDef.WeightedSpace A → ℝ) (x : EuclideanSpace ℝ (Fin n)),
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Matrix.PosDef.WeightedSpace A :=
      ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
        (Matrix.PosDef.weightedSpaceEquiv A).symm).toContinuousLinearEquiv
    e.symm (∇ f (e x)) = (A.1⁻¹).toEuclideanLin (∇ (f ∘ e) x))

/- Proposition 1.8.6 (2). Differentiating the transported weighted gradient gives the
intrinsic Hessian conjugated by the coordinate equivalence. In Euclidean coordinates
it is the Hessian of the pullback followed by the inverse metric. -/
#check (_root_.Matrix.PosDef.hessian_eq_inverse_comp_hessian :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef})
    (f : Matrix.PosDef.WeightedSpace A → ℝ) (x : EuclideanSpace ℝ (Fin n)),
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Matrix.PosDef.WeightedSpace A :=
      ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
        (Matrix.PosDef.weightedSpaceEquiv A).symm).toContinuousLinearEquiv
    let K : Matrix.PosDef.WeightedSpace A →L[ℝ] Matrix.PosDef.WeightedSpace A := hessian f (e x)
    let H₀ : Matrix.PosDef.WeightedSpace A →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (e.symm : Matrix.PosDef.WeightedSpace A →L[ℝ] EuclideanSpace ℝ (Fin n)).comp K
    let H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      H₀.comp (e : EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix.PosDef.WeightedSpace A)
    H = (A.1⁻¹).toEuclideanLin.toContinuousLinearMap.comp (hessian (f ∘ e) x))
