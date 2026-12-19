/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.RpowHypograph

noncomputable section

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_8_13.lean
Definition 5.4.8.13 defines the textbook region `Q₅` by the zero constrained sublevel set
of the gap `x - t^p` on `ℝ × [0, ∞)`. -/
#check (_root_.Real.rpowHypograph : ℝ → Set (ℝ × ℝ))

#check (_root_.Real.mem_rpowHypograph_iff : ∀ {p x t : ℝ},
  (x, t) ∈ Real.rpowHypograph p ↔ 0 ≤ t ∧ x ≤ Real.rpow t p)

/-- Definition 5.4.8.13: the set `Q₅`, namely the constrained hypograph-type region
`{(x, t) ∈ ℝ² | t ≥ 0, x ≤ t^p}`. -/
abbrev Q₅ (p : ℝ) : Set (ℝ × ℝ) :=
  Real.rpowHypograph p

/-- Membership in `Q₅ p` means exactly that `t ≥ 0` and `t^p ≥ x`. -/
@[simp] theorem mem_Q₅_iff {p x t : ℝ} :
    (x, t) ∈ Q₅ p ↔ 0 ≤ t ∧ t.rpow p ≥ x :=
  Real.mem_rpowHypograph_iff
