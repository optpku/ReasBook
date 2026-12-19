/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Equiv
import ReasLib.Optimization.QuasiNewton.LocalConvergence
import Mathlib.Tactic.Recall

noncomputable section

section Chapter05Assumption541

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Semantic recall: `lean_leansearch` surfaced local-inverse and local Lipschitz lemmas for
-- `ContDiffAt`/`ContDiffOn`, but no canonical bundled owner for this exact assumption package,
-- so this item keeps the source-faithful `ContDiffOn`/`fderiv` formulation explicit.

#check @_root_.HasQuasiNewtonLocalConvergenceAssumptions

/-- Membership in the local-convergence assumption package is membership in its ambient
domain `D`. -/
instance instMembershipPointHasQuasiNewtonLocalConvergenceAssumptions
    {D : Set Point} {F : Point → Point} :
    Membership Point (HasQuasiNewtonLocalConvergenceAssumptions D F) where
  mem _ x := x ∈ D

namespace HasQuasiNewtonLocalConvergenceAssumptions

recall _root_.HasQuasiNewtonLocalConvergenceAssumptions.mem_iff {D : Set Point} {F : Point → Point}
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) (x : Point) :
    x ∈ h ↔ x ∈ D

recall _root_.HasQuasiNewtonLocalConvergenceAssumptions.mem_xStar {D : Set Point} {F : Point → Point}
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    h.xStar ∈ h

#check @_root_.HasQuasiNewtonLocalConvergenceAssumptions.xStarInDomain

#check @_root_.HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse

#check @_root_.HasQuasiNewtonLocalConvergenceAssumptions.coe_xStarInDomain

#check @_root_.HasQuasiNewtonLocalConvergenceAssumptions.xStarInDomain_mem

end HasQuasiNewtonLocalConvergenceAssumptions

end Chapter05Assumption541
