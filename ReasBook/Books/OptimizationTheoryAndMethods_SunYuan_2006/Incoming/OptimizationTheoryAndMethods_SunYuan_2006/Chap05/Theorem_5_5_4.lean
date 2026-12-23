/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_5_4
import Mathlib.Tactic.Recall

open scoped BigOperators
noncomputable section
section
variable {n : ℕ}

-- S-046-L45
recall _root_.ssvmInverseUpdate_posDef (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (s y : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ)
    (hφ : 0 ≤ φ) (hγ : 0 < γ) (hsy : 0 < dotProduct s y) :
    (ssvmInverseUpdate H s y φ γ).PosDef

end
end

open scoped BigOperators
noncomputable section
section
variable {n : ℕ}
section QuadraticSsvmMethod
variable {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}

-- S-046-L86
recall _root_.ssvmMethod_conjugateSteps (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough n)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    dotProduct (A (i + 1) - A i) (G.mulVec (A (j + 1) - A j)) = 0

-- S-046-L98
recall _root_.ssvmMethod_step_eigenvector (A : SelfScalingVariableMetricMethod (quadraticObjective G b c))
    (hGsymm : G.IsSymm)
    (hMatrix0PosDef : A.matrix0.PosDef)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hGenerated : A.toGeneralQuasiNewtonMethod.GeneratedThrough n)
    (i k : ℕ) (hik : i ≤ k) (hk : k < n) :
    (A.matrix (k + 1)).mulVec (G.mulVec (A (i + 1) - A i)) =
      (Finset.Icc (i + 1) k).prod A.gamma • (A (i + 1) - A i)

end QuadraticSsvmMethod
end
end
