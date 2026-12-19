/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.EuclideanData
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Optimization.Algorithms.TrustRegion.SteihaugCG
import Mathlib.Tactic.Recall

noncomputable section

-- Semantic recall: `lean_leansearch` surfaced only generic quadratic-form and `Matrix.PosDef`
-- APIs, not a dedicated Steihaug-CG or trust-region-subproblem owner. Nearby Chapter 6 precedent
-- formalizes optimization algorithms as explicit structures carrying their iterates and update
-- laws, so this file keeps the Steihaug-CG method on that concrete surface.

section

variable {n : ℕ}

#check @_root_.matrixQuadratic

#check @_root_.steihaugWeightedNorm

/- The textbook weighted-norm notation `‖x‖_W` abbreviates `steihaugWeightedNorm W x`. -/
notation:100 "‖" x "‖_" W:max => steihaugWeightedNorm W x

#check @_root_.steihaugResidualPairing

#check @_root_.steihaugResidualNorm

#check @_root_.steihaugResidualPairingAt

#check @_root_.steihaugResidualNormAt

#check @_root_.steihaugInitialResidualNorm

#check @_root_.steihaugResidualThreshold

#print axioms matrixQuadratic
#print axioms steihaugWeightedNorm
#print axioms steihaugResidualPairing
#print axioms steihaugResidualNorm
#print axioms steihaugResidualPairingAt
#print axioms steihaugResidualNormAt
#print axioms steihaugInitialResidualNorm
#print axioms steihaugResidualThreshold

#check @_root_.SteihaugCGAlgorithm

#check @_root_.SteihaugCGAlgorithm.residualPairing

#check @_root_.SteihaugCGAlgorithm.residualNorm

#check @_root_.SteihaugCGAlgorithm.initialResidualNorm

#check @_root_.SteihaugCGAlgorithm.weightedNorm

#check @_root_.SteihaugCGAlgorithm.residualThreshold

recall _root_.SteihaugCGAlgorithm.step_next_eq (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hContinue : A.continuingIteration j) :
    A.step (j + 1) = A.step j + A.α j • A.searchDirection j

#check @_root_.SteihaugCGAlgorithm.gradient_next_eq

#check @_root_.SteihaugCGAlgorithm.preconditionedGradient_next_eq

recall _root_.SteihaugCGAlgorithm.searchDirection_next_eq (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hContinue : A.continuingIteration j)
    (hInterior : ‖A.step (j + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : A.residualThreshold ≤ A.residualNorm (j + 1)) :
    A.searchDirection (j + 1) =
      -A.preconditionedGradient (j + 1) + A.β j • A.searchDirection j

#check @_root_.SteihaugCGAlgorithm.quadraticModel

#print axioms SteihaugCGAlgorithm.quadraticModel

/-- A Steihaug-CG algorithm can be used as its sequence of trial steps `s_j`. -/
instance {n : ℕ} :
    CoeFun (SteihaugCGAlgorithm n) (fun _ ↦ ℕ → Point n) where
  coe A := A.step

end
