/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter14.OneSidedDirectionalDeriv
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative
import ReasLib.Analysis.Calculus.RightDirectionalDerivative
import ReasLib.Analysis.MetricSpace.Lipschitz
import ReasLib.Analysis.Calculus.DiniDirectionalDerivative

noncomputable section

open Filter

universe u v

section

variable {X : Type u} {Z : Type v}
variable [PseudoEMetricSpace X] [PseudoEMetricSpace Z]

-- Domain sampling for the local-Lipschitz bridge:
-- - mathlib core owners: `LipschitzOnWith`, `LocallyLipschitzOn`
-- - project comparison owner: `LocallyLipschitzAt`
-- - owner abstraction here: `LocallyLipschitzOn Y f`
-- - primitive pointwise clause: `∃ K t, t ∈ nhdsWithin x Y ∧ LipschitzOnWith K f t`
-- - derived API here: the source-facing pointwise bridge name
--   `LocallyLipschitzWithinAt Y f x`
-- The later directional/Clarke layer is genuinely real-valued and starts in the next section.

/-
Chapter14 Definition 14.1-extra-1: the global Lipschitz condition `(14.1.1)` on a set
and the canonical local-on-a-set owner are the mathlib notions
`LipschitzOnWith K f Y` and `LocallyLipschitzOn Y f`. -/
#check LipschitzOnWith
#check LocallyLipschitzOn

#check @_root_.LocallyLipschitzWithinAt

#check @_root_.locallyLipschitzWithinAt_iff

#check @_root_.LocallyLipschitzOn.locallyLipschitzWithinAt

#check @_root_.locallyLipschitzOn_iff_forall_locallyLipschitzWithinAt

end

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

#check @_root_.HasDirectionalTraceWithinDomain

#check @_root_.hasDirectionalTraceWithinDomain_iff

#check @_root_.directionalDerivWithinDomain

#check @_root_.mem_directionalDerivWithinDomain

#check @_root_.HasDirectionalDerivWithinAt

/-- `HasDirectionalDerivWithinAt Y f f' x d` is proposition-valued. -/
instance hasDirectionalDerivWithinAt_subsingleton
    (Y : Set X) (f : X → ℝ) (f' : ℝ) (x : Y) (d : X) :
    Subsingleton (HasDirectionalDerivWithinAt Y f f' x d) := inferInstance

#check @_root_.hasDirectionalDerivWithinAt_iff

#check @_root_.directionalDerivWithin

#check @_root_.directionalDerivWithin_eq_derivWithin

#check @_root_.directionalDerivWithinDomain_eventuallyEq_Ici

#check @_root_.HasDirectionalDerivWithinAt.directionalDerivWithin_eq

#check @_root_.upperDiniDirectionalDerivWithin

#check @_root_.upperDiniDirectionalDerivWithin_eq_limsup

#check @_root_.directionalDerivWithinDomain_sdiff_zero_eq

#check @_root_.clarkeDirectionalDerivWithinDomain

#check @_root_.mem_clarkeDirectionalDerivWithinDomain

#check @_root_.clarkeDirectionalDerivWithin

#check @_root_.clarkeDirectionalDerivWithin_eq_limsup

#check @_root_.constantBasePair_tendsto_clarkeDirectionalDerivWithinDomain

#check @_root_.upperDiniDirectionalDerivWithin_le_clarkeDirectionalDerivWithin

#check @_root_.upperDiniDirectionalDerivWithin_eq_of_hasDirectionalDerivWithinAt

#check @_root_.DirectionallyDifferentiableWithinAt

/-- `DirectionallyDifferentiableWithinAt Y f x` is proposition-valued. -/
instance directionallyDifferentiableWithinAt_subsingleton
    (Y : Set X) (f : X → ℝ) (x : Y) :
    Subsingleton (DirectionallyDifferentiableWithinAt Y f x) := inferInstance

#check @_root_.directionallyDifferentiableWithinAt_iff

private theorem directionalDerivWithinDomain_univ (x d : X) :
    directionalDerivWithinDomain Set.univ ⟨x, by simp⟩ d = Set.Ici 0 := by
  ext t
  simp [directionalDerivWithinDomain]

#check @_root_.hasDirectionalDerivWithinAt_univ_iff_hasOneSidedDirectionalDerivAt

#check @_root_.directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv

#check @_root_.directionallyDifferentiableWithinAt_univ_iff

#check @_root_.ClarkeRegularWithinAt

/-- `ClarkeRegularWithinAt Y f x` is proposition-valued. -/
instance clarkeRegularWithinAt_subsingleton (Y : Set X) (f : X → ℝ) (x : Y) :
    Subsingleton (ClarkeRegularWithinAt Y f x) := inferInstance

#check @_root_.clarkeRegularWithinAt_iff

#check @_root_.ClarkeRegularOn

/-- `ClarkeRegularOn Y f` is proposition-valued. -/
instance clarkeRegularOn_subsingleton (Y : Set X) (f : X → ℝ) :
    Subsingleton (ClarkeRegularOn Y f) := inferInstance

#check @_root_.clarkeRegularOn_iff

end
