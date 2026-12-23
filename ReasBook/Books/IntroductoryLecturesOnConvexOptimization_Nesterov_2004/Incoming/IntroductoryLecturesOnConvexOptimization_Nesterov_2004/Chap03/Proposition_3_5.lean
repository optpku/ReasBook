/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.HyperbolicRegion
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Analysis.Convex.ReciprocalExtension

open scoped WithTopConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_5.lean
Proposition 3.5 (1): the reciprocal function `x ↦ 1 / x` is convex on `(0, ∞)`. The inverse and
division presentations agree by `one_div`. The reciprocal is also the `(-1)`-power on this ray,
where strict convexity implies convexity. -/
#check (_root_.convexOn_inv_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x⁻¹))
example : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => 1 / x) := by
  simpa only [one_div] using _root_.convexOn_inv_Ioi

/- The chapter extends the reciprocal on `(0, ∞)` by `⊤` on `(-∞, 0]`. Its effective domain
and epigraph use the chapter's `dom` and `effectiveEpigraph` from Definition 3.3. The effective
epigraph agrees with the Chapter 2 reciprocal epigraph: at a positive first coordinate,
the inequality between finite `WithTop` values is the real height inequality. -/
#check (_root_.WithTopConvexAnalysis.positiveReciprocalExtension : ℝ → WithTop ℝ)

#check (_root_.WithTopConvexAnalysis.positiveReciprocalExtension_apply :
  ∀ x : ℝ, WithTopConvexAnalysis.positiveReciprocalExtension x =
    if 0 < x then ((1 / x : ℝ) : WithTop ℝ) else ⊤)

#check (_root_.WithTopConvexAnalysis.effectiveEpigraph_positiveReciprocalExtension :
  WithTopConvexAnalysis.effectiveEpigraph WithTopConvexAnalysis.positiveReciprocalExtension =
    ReasLib.Analysis.Convex.reciprocalEpigraph)

/- Proposition 3.5 (2): the extended reciprocal is closed, equivalently lower semicontinuous.
Its strict superlevel sets are open. At nonpositive thresholds they are all of `ℝ`, at
positive finite thresholds they are open left rays, and at `⊤` the superlevel set is empty.
The real-plane epigraph is closed and hence sequentially closed. In the sequential argument
from the text, convergent heights are eventually bounded above, keeping positive first
coordinates away from zero so continuity of inversion passes the inequality to the limit. -/
#check (_root_.WithTopConvexAnalysis.positiveReciprocalExtension_preimage_Ioi_coe :
  ∀ r : ℝ, WithTopConvexAnalysis.positiveReciprocalExtension ⁻¹' Set.Ioi (r : WithTop ℝ) =
    if r ≤ 0 then Set.univ else Set.Iio (1 / r))

#check (_root_.WithTopConvexAnalysis.lowerSemicontinuous_positiveReciprocalExtension :
  LowerSemicontinuous WithTopConvexAnalysis.positiveReciprocalExtension)

#check (_root_.ReasLib.Analysis.Convex.isClosed_reciprocalEpigraph :
  IsClosed ReasLib.Analysis.Convex.reciprocalEpigraph)

#check (_root_.ReasLib.Analysis.Convex.isSeqClosed_reciprocalEpigraph :
  IsSeqClosed ReasLib.Analysis.Convex.reciprocalEpigraph)

/- Proposition 3.5 (3): the extension is finite exactly at positive points, so its effective
domain is `(0, ∞)`. Proposition 3.5 (4): this effective domain is open in `ℝ`. -/
#check (_root_.WithTopConvexAnalysis.mem_dom_positiveReciprocalExtension_iff :
  ∀ x : ℝ, x ∈ dom WithTopConvexAnalysis.positiveReciprocalExtension ↔ 0 < x)

#check (_root_.WithTopConvexAnalysis.dom_positiveReciprocalExtension :
  dom WithTopConvexAnalysis.positiveReciprocalExtension = Set.Ioi (0 : ℝ))

#check (_root_.WithTopConvexAnalysis.isOpen_dom_positiveReciprocalExtension :
  IsOpen (dom WithTopConvexAnalysis.positiveReciprocalExtension))
