/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Dual
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_6
import ReasLib.Optimization.Algorithms.Subgradient.Normalized
import Mathlib.Tactic.Recall

noncomputable section

universe u

section

variable {E : Type u}

/-- The solution set `S*` of `f`, written `S⋆[f]`, is the set of global minimizers of `f` on
the ambient space. -/
def optimalSolutionSet (f : E → ℝ) : Set E :=
  {x | IsMinOn f Set.univ x}

notation:max "S⋆[" f "]" => optimalSolutionSet f

/-- Membership in `S⋆[f]` is exactly the global-minimizer condition for `f`. -/
@[simp] theorem mem_optimalSolutionSet_iff
    (f : E → ℝ) (x : E) :
    x ∈ S⋆[f] ↔ IsMinOn f Set.univ x :=
  Iff.rfl

/-- Infimum of the values of a real-valued objective on its whole domain. -/
noncomputable def unconstrainedInfimum (f : E → ℝ) : ℝ := sInf (Set.range f)

notation:max "f⋆[" f "]" => unconstrainedInfimum f

/-- Unfolding `f⋆[f]` gives the infimum of the range of `f`. -/
@[simp] theorem optimalValue_eq_sInf_range
    (f : E → ℝ) :
    f⋆[f] = sInf (Set.range f) :=
  rfl

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "DualSpace" => StrongDual ℝ E

-- Layer triage:
-- * source-facing: `optimalSolutionSet`, `optimalValue`, `SubgradientMethod`
-- * core/canonical: the Chapter 14 convex subdifferential owner `subdifferential`
--   from `Lemma_14_1_6`
-- * bridge/view: `normalizedSubgradientDirection` and `SubgradientMethod.directionAt`


variable [CompleteSpace E]

#check @_root_.normalizedSubgradientDirection

#check @_root_.normalizedSubgradientDirection_eq

#check @_root_.SubgradientMethod

namespace SubgradientMethod

/-- A subgradient method can be evaluated at stage `k` as its iterate `x_k`. -/
instance : CoeFun (_root_.SubgradientMethod E) (fun _ ↦ ℕ → E) where
  coe method := method.iterate

/-- Evaluating `method` as a function returns its iterate sequence. -/
theorem coe_apply (method : _root_.SubgradientMethod E) (k : ℕ) :
    method k = method.iterate k :=
  rfl

#check @_root_.SubgradientMethod.objectiveValueAt

#check @_root_.SubgradientMethod.objectiveValueAt_eq

#check @_root_.SubgradientMethod.directionAt

#check @_root_.SubgradientMethod.directionAt_eq

recall _root_.SubgradientMethod.subgradient_mem_at (method : SubgradientMethod E) {k : ℕ} (hk : 1 ≤ k) :
    method.subgradient k ∈ subdifferentialAt method.objective (method.iterate k)

#check @_root_.SubgradientMethod.iterate_succ_eq_add_direction

end SubgradientMethod

#print axioms normalizedSubgradientDirection
#print axioms optimalSolutionSet
#print axioms unconstrainedInfimum

end
