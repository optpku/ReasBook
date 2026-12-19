/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import ReasLib.Analysis.Calculus.GeneralizedJacobian
import ReasLib.Analysis.Calculus.GeneralizedJacobian.Matrix

noncomputable section

open Filter

section

-- Domain sampling:
-- * primary domain: generalized Jacobians in real normed-space nonsmooth analysis
-- * mathlib owners sampled in this domain: `fderiv`, `convexHull`, `LinearMap.toMatrix`
-- * Chapter 14 owner pattern sampled nearby: `clarkeDifferential` in `Lemma_14_1_3` and the
--   bridge file `Definition_14_2_extra_1` keep only the intrinsic owner public, with view
--   surfaces derived from it.
-- * source/core/bridge triage here:
--   source-facing owner: `generalizedJacobian F x : Set (X →L[ℝ] Y)`
--   bridge/view layer: the Euclidean coordinate-matrix specialization
--   `jacobianMatrixOfMap` and `generalizedJacobianMatrix`
-- The sequential differentiability/limit construction is therefore kept only inside the owner
-- definition instead of being exported as parallel public helper sets.
universe u v

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

#check @_root_.generalizedJacobian


open scoped GeneralizedJacobian

#check @_root_.mem_generalizedJacobian_iff

/-- The generalized-Jacobian notation `∂ F` is just the owner `generalizedJacobian F`. -/
theorem generalizedJacobian_eq (F : X → Y) : (∂ F) = generalizedJacobian F :=
  rfl

end

open scoped GeneralizedJacobian

section

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ValuePoint" => EuclideanSpace ℝ (Fin m)
local notation "JacobianMap" => Point →L[ℝ] ValuePoint
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

#check @_root_.jacobianMatrixOfMap

#check @_root_.jacobianMapOfMatrix

#check @_root_.jacobianMapOfMatrix_jacobianMatrixOfMap

#check @_root_.jacobianMatrixOfMap_jacobianMapOfMatrix

#check @_root_.generalizedJacobianMatrix

#check @_root_.mem_generalizedJacobianMatrix_iff

#print axioms jacobianMatrixOfMap
#print axioms generalizedJacobian
#print axioms generalizedJacobianMatrix

end
