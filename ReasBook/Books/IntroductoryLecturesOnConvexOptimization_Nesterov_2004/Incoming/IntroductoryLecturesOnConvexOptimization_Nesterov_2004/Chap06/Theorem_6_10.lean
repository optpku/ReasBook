/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_41
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_43
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Lemma_6_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Proposition_6_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Proposition_6_33
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Theorem_6_9
import ReasLib.Analysis.Matrix.SpectralSeriesBound

noncomputable section

open RealSymmetricMatrixSpace
open scoped RealSymmetricMatrixSpace MatrixOrder
variable {n : ℕ}
local notation "SymmMat" => 𝕊^n

attribute [local instance 3100] symmetricMatrixNormedAddCommGroup symmetricMatrixNormedSpace
attribute [local instance 3200] AnalyticSymmetricSpectralFunction.symmSemi

/-- The scalar function attached to the source coefficient sequence of Theorem 6.10. -/
abbrev theoremSixTenScalarFun (a : ℕ → ℝ) : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum a

/-- The matrix domain of Theorem 6.10: every eigenvalue lies in the scalar convergence ball. -/
def theoremSixTenDom (a : ℕ → ℝ) : Set SymmMat :=
  {X | ∀ i : Fin n,
    eigenvalues X i ∈ Metric.eball (0 : ℝ) ((FormalMultilinearSeries.ofScalars ℝ a).radius)}

/-- The spectral matrix function induced by the source coefficient sequence of Theorem 6.10. -/
def theoremSixTenMatrixFun (a : ℕ → ℝ) : SymmMat → ℝ :=
  fun X ↦ ∑ i : Fin n, theoremSixTenScalarFun a (eigenvalues X i)

/-- Theorem 6.10: if `a` defines a real power series with positive radius of convergence and
nonnegative coefficients in every degree `k ≥ 2`, then every `X` in the induced spectral domain
and every symmetric direction `H` satisfy the Hessian quadratic-form bound for the corresponding
spectral sum. -/
theorem hessianQuadraticForm_le_absEigenvalueSquareSum
    (a : ℕ → ℝ)
    (ha_radius : 0 < (FormalMultilinearSeries.ofScalars ℝ a).radius)
    (ha_nonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ a k)
    (X : SymmMat)
    (hX : X ∈ theoremSixTenDom a)
    (H : SymmMat) :
    (iteratedFDeriv ℝ 2 (theoremSixTenMatrixFun a) X) ![H, H] ≤
      ∑ i : Fin n,
        (iteratedDeriv 2 (theoremSixTenScalarFun a) (eigenvalues (|X| : SymmMat) i)) *
          ((eigenvalues (|H| : SymmMat) i) ^ (2 : ℕ)) := by
  let Φ : AnalyticSymmetricSpectralFunction :=
    ⟨a, ha_radius, ha_nonneg⟩
  exact Φ.hessian_le_absEigenvalues X H hX
