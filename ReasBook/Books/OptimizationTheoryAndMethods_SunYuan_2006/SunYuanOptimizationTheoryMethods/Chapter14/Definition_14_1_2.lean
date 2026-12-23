/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Data.Set.Basic
import SunYuanOptimizationTheoryMethods.Chapter14.LocallyLipschitzAt
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_extra_1
import ReasLib.Analysis.Calculus.ClarkeDifferential
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative

noncomputable section

-- Domain sampling:
-- * primary domain: Clarke generalized differentials on real normed spaces
-- * sampled chapter owners: `clarkeDirectionalDerivWithin`, `LocallyLipschitzAt`
-- * sampled ambient/project owners: `StrongDual`, `ContinuousLinearMap.sSup_unitClosedBall_eq_norm`
-- * core/canonical owner reused here: `clarkeDirectionalDerivWithin`
-- * source-facing layer here: the whole-space specialization in Definition 14.1.2
-- * primitive data: the domain-sensitive Clarke owner from `Definition_14_1_extra_1`
-- * derived API here: the `Set.univ` bridge, the whole-space Clarke differential, and the
--   local-Lipschitz real-valued bridge from the canonical `EReal`-valued owner

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "DualSpace" => StrongDual ℝ E

#check @_root_.clarkeDirectionalDeriv


open scoped ClarkeDirectionalDerivative

#check @_root_.clarkeDirectionalDeriv_eq_limsup

#check @_root_.wholeSpaceClarkePairFilter_neBot

#check @_root_.eventuallyMemClosedBallEndpoints_of_closedBallLipschitz

#check @_root_.eventuallyAbsClarkeQuotient_le_of_closedBallLipschitz

#check @_root_.clarkeDirectionalDeriv_bounds_of_closedBallLipschitz

#check @_root_.clarkeDirectionalDeriv_ne_top_ne_bot_of_locallyLipschitzAt

#check @_root_.clarkeDirectionalDerivReal

#check @_root_.coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt

#check @_root_.clarkeDifferential


open scoped ClarkeDifferential

#check @_root_.mem_clarkeDifferential_iff

/- Chapter14 Definition 14.1.2 (2): recall the canonical operator-norm theorem on the dual space;
for `ξ : StrongDual ℝ E`, this is the standard closed-unit-ball formula for `‖ξ‖`. -/
#check ContinuousLinearMap.sSup_unitClosedBall_eq_norm

#print axioms clarkeDirectionalDeriv
#print axioms clarkeDifferential

end
