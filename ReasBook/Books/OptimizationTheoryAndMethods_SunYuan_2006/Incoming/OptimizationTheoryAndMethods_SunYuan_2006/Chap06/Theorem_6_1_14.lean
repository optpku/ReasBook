/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_13
import ReasLib.Optimization.Algorithms.TrustRegion.SteihaugCG.StepBounds

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Theorem_6_1_14.lean
Theorem 6.1.14 gives four consequences for the Steihaug-CG trace.
(1) The quadratic model strictly decreases at the next continuing iterate.
(2) The weighted norm strictly increases at the next continuing iterate.
Both comparisons use the earlier continuing, interior, residual-passing history.
(3) At an interior residual stop, boundary overshoot, or negative-curvature stop,
the returned step has strictly larger weighted norm than the current iterate
under the stated history. The two boundary exits attain the radius exactly.
(4) The returned step is feasible at every exit, including the initial residual stop.
-/
#check (_root_.SteihaugCGAlgorithm.quadraticModel_step_succ_lt :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) (f : ℝ) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j),
    A.quadraticModel f (A.step (j + 1)) < A.quadraticModel f (A.step j))

#check (_root_.SteihaugCGAlgorithm.weightedNorm_step_succ_lt :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j),
    ‖A.step j‖_A.weightMatrix < ‖A.step (j + 1)‖_A.weightMatrix)

#check (_root_.SteihaugCGAlgorithm.step_lt_returned_and_le_radius_of_residualStop :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInteriorHistory : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidualHistory : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j)
    (hInterior : ‖A.step (j + 1)‖_A.weightMatrix < A.Δ)
    (hResidualStop : A.residualNorm (j + 1) < A.residualThreshold),
    ‖A.step j‖_A.weightMatrix < ‖A.returnedStep‖_A.weightMatrix ∧
      ‖A.returnedStep‖_A.weightMatrix ≤ A.Δ)

#check (_root_.SteihaugCGAlgorithm.step_lt_returned_and_eq_radius_of_boundary :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (_hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j)
    (hOvershoot : A.Δ ≤ ‖A.step (j + 1)‖_A.weightMatrix),
    ‖A.step j‖_A.weightMatrix < ‖A.returnedStep‖_A.weightMatrix ∧
      ‖A.returnedStep‖_A.weightMatrix = A.Δ)

#check (_root_.SteihaugCGAlgorithm.step_lt_returned_and_eq_radius_of_negativeCurvature :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (_hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hActive : A.activeIteration j)
    (hNonpositiveCurvature :
      matrixQuadratic A.hessianApprox (A.searchDirection j) ≤ 0),
    ‖A.step j‖_A.weightMatrix < ‖A.returnedStep‖_A.weightMatrix ∧
      ‖A.returnedStep‖_A.weightMatrix = A.Δ)

#check (_root_.SteihaugCGAlgorithm.weightedNorm_step_lt_returnedStep :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hTerminal : A.terminalStopAt j),
    ‖A.step j‖_A.weightMatrix < ‖A.returnedStep‖_A.weightMatrix)

#check (_root_.SteihaugCGAlgorithm.returnedStep_le_radius_of_initialStop :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n)
    (hInitialStop : A.initialResidualNorm < A.residualThreshold),
    ‖A.returnedStep‖_A.weightMatrix ≤ A.Δ)

#check (_root_.SteihaugCGAlgorithm.returnedStep_le_radius :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hTerminal : A.initialOrTerminalStopAt j),
    ‖A.returnedStep‖_A.weightMatrix ≤ A.Δ)

#check (_root_.SteihaugCGAlgorithm.residualStopAt :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) (j : ℕ), Prop)

#check (_root_.SteihaugCGAlgorithm.boundaryStopAt :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) (j : ℕ), Prop)

#check (_root_.SteihaugCGAlgorithm.negativeCurvatureStopAt :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) (j : ℕ), Prop)

#check (_root_.SteihaugCGAlgorithm.terminalStopAt :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) (j : ℕ), Prop)

#check (_root_.SteihaugCGAlgorithm.initialOrTerminalStopAt :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) (j : ℕ), Prop)

#check (_root_.SteihaugCGAlgorithm.weightedNorm_step_zero :
  ∀ {n : ℕ} (A : SteihaugCGAlgorithm n),
    ‖A.step 0‖_A.weightMatrix = 0)
