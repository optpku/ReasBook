/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

open MeasureTheory

variable {n : ℕ}
variable (S : Set (EuclideanSpace ℝ (Fin n)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_54.lean
Definition 3.54. The center of gravity of a set `S ⊆ ℝⁿ` is the Lebesgue set average
of the identity on `S`. The notation `⨍ x in S, x ∂volume` applies
`MeasureTheory.average` to Lebesgue volume restricted to `S` and the identity map. -/
#check (MeasureTheory.average ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict S)
  (fun x : EuclideanSpace ℝ (Fin n) ↦ x) : EuclideanSpace ℝ (Fin n))

/- The normalized-integral formula for the centroid is the identity-function specialization of the
`MeasureTheory.setAverage_eq` theorem. Under its own hypotheses, `Convex.set_average_mem`
gives membership of the set average in a convex set. -/
#check (MeasureTheory.setAverage_eq volume (fun x : EuclideanSpace ℝ (Fin n) ↦ x) S :
  (⨍ x in S, x ∂volume) =
    (volume.real S)⁻¹ • (∫ x in S, x ∂volume))
