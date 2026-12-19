/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_41
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_42
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_3
import ReasLib.Analysis.Matrix.PosSemidefPowerTrace
import ReasLib.Analysis.Matrix.PowerTrace
import ReasLib.LinearAlgebra.Matrix.Trace
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Proposition_6_33

open RealSymmetricMatrixSpace
open scoped BigOperators MatrixOrder RealSymmetricMatrixSpace

noncomputable section

variable {n : ℕ}

-- The local calculus and the Frobenius formula use different norms on the same vector space.
private theorem iteratedFDerivTwo_comp_linearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (e : E ≃ₗ[ℝ] F) (f : F → ℝ) (x h : E) :
    iteratedFDeriv ℝ 2 (f ∘ e) x ![h, h] = iteratedFDeriv ℝ 2 f (e x) ![e h, e h] := by
  let g := e.toContinuousLinearEquiv
  have hm := g.iteratedFDerivWithin_comp_right f (s := Set.univ)
    uniqueDiffOn_univ (x := x) (Set.mem_univ _) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hm
  have hEval := congrArg (fun m : E [×2]→L[ℝ] ℝ ↦ m ![h, h]) hm
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hEval
  have hDirections : (fun i : Fin 2 ↦ g (![h, h] i)) = ![e h, e h] := by
    funext i
    fin_cases i <;> rfl
  exact hEval.trans (congrArg (iteratedFDeriv ℝ 2 f (e x)) hDirections)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Theorem_6_9.lean -/
/-- For every natural degree `k`, the Hessian quadratic form of `π[k]` at a real symmetric
matrix `X` in the symmetric direction `H` is bounded by `k(k - 1)` times the pairing of
the `(k - 2)`nd powers of the ordered eigenvalues of `CFC.abs X` with the squared ordered
eigenvalues of `CFC.abs H`. -/
theorem powerTrace_iteratedFDeriv_two_le_absEigenvaluePairing
    (k : ℕ) (X H : 𝕊^n) :
    let ambientGroup : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
      Matrix.frobeniusNormedAddCommGroup
    let sourceGroup : NormedAddCommGroup (𝕊^n) :=
      @Submodule.normedAddCommGroup ℝ _ _ ambientGroup _
        (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    let sourceSpace : @NormedSpace ℝ (𝕊^n) _ sourceGroup.toSeminormedAddCommGroup :=
      @Submodule.normedSpace ℝ ℝ _ _ _ _ ambientGroup.toSeminormedAddCommGroup
        Matrix.frobeniusNormedSpace _ _
        (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    (@iteratedFDeriv ℝ _ (𝕊^n) sourceGroup sourceSpace ℝ _ _ 2 (π[k]) X) ![H, H] ≤
      (((k * (k - 1) : ℕ) : ℝ) *
        ∑ i : Fin n,
          (((Matrix.nonneg_iff_posSemidef.mp
              (CFC.abs_nonneg ((X : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^
            (k - 2)) *
            (((Matrix.nonneg_iff_posSemidef.mp
                (CFC.abs_nonneg ((H : Matrix (Fin n) (Fin n) ℝ)))).isHermitian.eigenvalues i) ^
              (2 : ℕ))) := by
  intro ambientGroup sourceGroup sourceSpace
  have hcomp : (π[k] : 𝕊^n → ℝ) ∘ LinearEquiv.refl ℝ (𝕊^n) = (π[k] : 𝕊^n → ℝ) := by
    funext Y
    rfl
  have htransport :=
    @iteratedFDerivTwo_comp_linearEquiv (𝕊^n) (𝕊^n) sourceGroup sourceSpace
      symmetricMatrixNormedAddCommGroup symmetricMatrixNormedSpace _
      (LinearEquiv.refl ℝ (𝕊^n)) (π[k]) X H
  simp only [hcomp, LinearEquiv.refl_apply] at htransport
  rw [htransport]
  exact RealSymmetricMatrixSpace.iteratedFDeriv_two_powerTrace_le_absEigenvaluePairing k X H
