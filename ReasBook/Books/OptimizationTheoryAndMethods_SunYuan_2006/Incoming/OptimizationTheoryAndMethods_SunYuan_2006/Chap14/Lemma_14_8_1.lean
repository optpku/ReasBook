/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_8_1
import Mathlib.Tactic.Recall

noncomputable section
section Chapter14Lemma1481
variable {n m : ℕ}
open scoped GeneralizedJacobian
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ValuePoint" => EuclideanSpace ℝ (Fin m)
local notation "JacobianMap" => Point →L[ℝ] ValuePoint
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ
variable (F : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin m))) (x : (EuclideanSpace ℝ (Fin n)))

-- S-115-L47
recall _root_.oneSidedDirectionalDeriv_lipschitz (h_local : LocallyLipschitzAt F x)
    (h_dir :
      ∀ h : Point, HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F x h) x h) :
    ∃ L : NNReal, LipschitzWith L (fun h ↦ oneSidedDirectionalDeriv F x h)

-- S-115-L58
recall _root_.exists_mem_generalizedJacobian_eq_oneSidedDirectionalDeriv (h_local : LocallyLipschitzAt F x)
    (h_dir :
      ∀ h : Point, HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F x h) x h)
    (h : Point) :
    ∃ A : JacobianMap, A ∈ (∂ F) x ∧
      oneSidedDirectionalDeriv F x h = A h

-- S-115-L69
recall _root_.exists_mem_generalizedJacobianMatrix_eq_oneSidedDirectionalDeriv (h_local : LocallyLipschitzAt F x)
    (h_dir :
      ∀ h : Point, HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F x h) x h)
    (h : Point) :
    ∃ V : JacobianMatrix, V ∈ generalizedJacobianMatrix F x ∧
      oneSidedDirectionalDeriv F x h = Matrix.toEuclideanLin V h

end Chapter14Lemma1481
end
