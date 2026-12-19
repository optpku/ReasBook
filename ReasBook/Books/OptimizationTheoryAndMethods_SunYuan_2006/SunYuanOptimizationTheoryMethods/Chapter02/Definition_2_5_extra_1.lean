/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_2
import Mathlib.Order.Bounds.Basic
import ReasLib.Optimization.LineSearch.ArmijoBacktracking

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Source/core/bridge triage:
-- * source-facing: admissible Armijo parameters and the first accepted exponent `mk`
--   for the geometric trial steps `τ, β * τ, β ^ 2 * τ, ...`;
-- * core/canonical: `armijoBacktrackingAccepts`, `IsBacktrackingLineSearchStep`, and
--   `IsBacktrackingStepSequence`;
-- * bridge/view: `armijoAcceptsAtExponent` records the textbook exponent-indexed view
--   by evaluating the canonical Armijo predicate on the geometric backtracking steps.

#check @_root_.ArmijoParameters

/-- Armijo parameter data is proposition-valued, hence subsingleton. -/
instance armijoParametersSubsingleton (β ρ τ : ℝ) :
    Subsingleton (ArmijoParameters β ρ τ) := inferInstance

#check @_root_.armijoParameters_iff

namespace ArmijoParameters

#check @_root_.ArmijoParameters.geometricStepSequence

end ArmijoParameters

#check @_root_.armijoAcceptsAtExponent

#check @_root_.armijoAcceptsAtExponent_iff_armijoBacktrackingAccepts

#check @_root_.armijoAcceptsAtExponent_iff

#check @_root_.IsArmijoIndex

/-- An Armijo index witness is proposition-valued, hence subsingleton. -/
instance isArmijoIndexSubsingleton
    (f : E → ℝ) (xk dk gk : E) (β ρ τ : ℝ) (mk : ℕ) :
    Subsingleton (IsArmijoIndex f xk dk gk β ρ τ mk) := inferInstance

#check @_root_.isArmijoIndex_iff

namespace IsArmijoIndex

#check @_root_.IsArmijoIndex.accepts

#check @_root_.IsArmijoIndex.not_accepts_of_lt

#check @_root_.IsArmijoIndex.le_of_accepts

#check @_root_.IsArmijoIndex.isLeastAcceptedExponent

end IsArmijoIndex

#check @_root_.isArmijoIndex_iff_isLeastAcceptedExponent


end
