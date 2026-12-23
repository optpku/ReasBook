/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.InnerProductSpace.OrientedHyperplane

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_4_1.lean
Definition 3.1.4.1 specifies a hyperplane by a chosen nonzero normal and a real offset.
In the textbook the ambient space is ℝⁿ. The coordinates determine the carrier and the
four half-spaces, and are retained in the support and point-separation predicates.
An affine subspace represents the carrier, while a side relation compares points relative
to that carrier. The chosen coordinates also specify which side is lower.
-/
#check (@_root_.AffineHyperplane :
  (E : Type u) → [SeminormedAddCommGroup E] → [InnerProductSpace ℝ E] → Type u)

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

#check (_root_.AffineHyperplane.carrier : AffineHyperplane E → Set E)
#check (_root_.AffineHyperplane.closedLowerHalfspace : AffineHyperplane E → Set E)
#check (_root_.AffineHyperplane.closedUpperHalfspace : AffineHyperplane E → Set E)
#check (_root_.AffineHyperplane.openLowerHalfspace : AffineHyperplane E → Set E)
#check (_root_.AffineHyperplane.openUpperHalfspace : AffineHyperplane E → Set E)
#check (_root_.AffineHyperplane.IsSupporting : AffineHyperplane E → Set E → Prop)
#check (_root_.AffineHyperplane.SeparatesPointFrom : AffineHyperplane E → Set E → E → Prop)
#check (_root_.AffineHyperplane.StrictlySeparatesPointFrom : AffineHyperplane E → Set E → E → Prop)
#check (_root_.nesterovHyperplane : E → ℝ → Set E)
#check (_root_.IsSupportingHyperplane : Set E → E → ℝ → Prop)
#check (_root_.SeparatesPointFromWith : Set E → E → E → ℝ → Prop)
#check (_root_.StrictlySeparatesPointFromWith : Set E → E → E → ℝ → Prop)

noncomputable section

namespace AffineHyperplane

/-- An affine hyperplane coerces to its defining carrier set. This is not `SetLike`, since
different normal/offset pairs can determine the same geometric hyperplane. -/
instance instCoeSet : Coe (AffineHyperplane E) (Set E) where
  coe H := H.carrier

/-- An affine hyperplane can be used as its carrier membership predicate. -/
instance instMembership : Membership E (AffineHyperplane E) where
  mem H x := x ∈ (H : Set E)

/-- Membership in the coerced set of an affine hyperplane is exactly its defining level-set
equation. -/
@[simp] theorem mem_coe {H : AffineHyperplane E} {x : E} :
    x ∈ (H : Set E) ↔ inner ℝ H.normal x = H.offset :=
  mem_carrier_iff

/-- Membership in an affine hyperplane is exactly the defining inner-product equation
`⟪H.normal, x⟫ = H.offset`. -/
@[simp] theorem mem_iff {H : AffineHyperplane E} {x : E} :
    x ∈ H ↔ inner ℝ H.normal x = H.offset :=
  mem_carrier_iff

end AffineHyperplane

end
