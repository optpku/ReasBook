/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Asymptotics.SoftBigO

open Asymptotics

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_66.lean
Definition 7.66 uses soft Big-O in filtered complexity estimates. The comparison remembers
a natural-valued size parameter and allows an omitted polylogarithmic factor. Restoring a
power of `log (size + 2)` gives an ordinary filtered Big-O bound on the real-valued functions. -/
#check (_root_.Asymptotics.IsSoftBigO :
  ∀ {α : Type u}, Filter α → (α → ℕ) → (α → ℝ) → (α → ℝ) → Prop)

/- Unfolding the soft Big-O comparison gives the existential logarithmic exponent and
the corresponding ordinary Big-O comparison along the same filter. -/
#check (_root_.Asymptotics.isSoftBigO_iff :
  ∀ {α : Type u} {l : Filter α} {size : α → ℕ} {f g : α → ℝ},
    _root_.Asymptotics.IsSoftBigO l size f g ↔
      ∃ logPower : ℕ, f =O[l] fun x ↦ (Real.log ((size x : ℝ) + 2)) ^ logPower * g x)
