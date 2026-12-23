/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Constraints.Penalty

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_10_14.lean
Definition 1.10.14. A continuous real-valued map `Phi` is a penalty function for `F` if it
is everywhere nonnegative and vanishes exactly on `F`. Equivalently, membership in `F`
is characterized by `Phi x = 0`. The map vanishes on `F` in the sense of `Set.EqOn` and
is strictly positive on its complement. The set `F` is closed because it is the continuous
preimage of the real singleton `{0}`.
-/
#check (_root_.IsPenaltyFunction : ∀ {E : Type u} [TopologicalSpace E], Set E → C(E, ℝ) → Prop)
