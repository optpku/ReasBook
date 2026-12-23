/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.HyperbolicRegion

-- Declarations for this item will be appended below by the statement pipeline.

open ReasLib.Analysis.Convex
open scoped Pointwise

/-!
Primary domain: convex-geometric subsets of `ℝ²` expressed as owner sets in `Set (ℝ × ℝ)`,
with Proposition 2.15 stated directly as pointwise set identities.

Relevant owner-style declarations sampled before refining this file:
* `reciprocalEpigraph`, the reciprocal epigraph `Q`
* `nonnegativeHorizontalRay`, the nonnegative first-coordinate ray `ℝ_+^{1,2}`
* `Set.mem_add`, the canonical bridge for pointwise Minkowski addition of sets
* `Set.mem_sub`, the canonical bridge for pointwise set subtraction

Owner abstraction:
* the reciprocal epigraph and the nonnegative first-coordinate ray are imported from
  `ReasLib.Analysis.Convex.HyperbolicRegion`. The resulting identities are stated in
  `Set (ℝ × ℝ)`.

Primitive data:
* none locally; both owner sets are imported

Derived API:
* the two source-facing set equalities of Proposition 2.15

Source/core/bridge triage:
* source-facing: the two set identities asserted in Proposition 2.15
* core/canonical: the imported owner sets as subsets of `ℝ × ℝ`, together with pointwise `Set`
  addition and subtraction
* bridge/view: the imported membership theorems
-/

/- Proposition 2.15 (1): subtracting the nonnegative first-coordinate ray from `Q` gives exactly
the open upper half-plane `{x ∈ ℝ² | x₂ > 0}`. -/
-- Proof sketch: if `y = x - r` with `x ∈ Q` and `r` on the horizontal ray, then the second
-- coordinate is unchanged and remains positive because `x.1 > 0` and `x.2 ≥ 1 / x.1`. For the
-- reverse inclusion, given `y.2 > 0`, choose `x.1` large enough so that `1 / x.1 ≤ y.2` and
-- `y.1 ≤ x.1`, then set `x := (x.1, y.2)` and `r := x - y`.
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_15.lean -/
#check (_root_.ReasLib.Analysis.Convex.reciprocalEpigraph_sub_nonnegativeHorizontalRay :
  reciprocalEpigraph - nonnegativeHorizontalRay = {x : ℝ × ℝ | 0 < x.2})

/- Proposition 2.15 (2): adding the nonnegative first-coordinate ray to `Q` leaves `Q`
unchanged. -/
-- Proof sketch: adding `(r, 0)` only increases the first coordinate, so the reciprocal bound
-- `1 / x₁` decreases while the second coordinate stays fixed; the opposite inclusion follows from
-- the zero vector lying on the ray.
#check (_root_.ReasLib.Analysis.Convex.reciprocalEpigraph_add_nonnegativeHorizontalRay :
  reciprocalEpigraph + nonnegativeHorizontalRay = reciprocalEpigraph)
