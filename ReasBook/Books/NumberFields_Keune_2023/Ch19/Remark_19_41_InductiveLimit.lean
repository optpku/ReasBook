/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TopGrp

noncomputable section

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

/-- The structure map `G i → lim G i` of the inductive limit of a directed system of groups `F`:
it sends `x : G i` to the class of the pair `⟨i, x⟩` in the filtered colimit
`GrpCat.FilteredColimits.G F`. -/
def limitLeg (F : ι ⥤ GrpCat.{u}) (i : ι) : F.obj i → GrpCat.FilteredColimits.G F :=
  fun x ↦ GrpCat.FilteredColimits.G.mk F ⟨i, x⟩

/-- The structure map `limitLeg F i` is the class of `⟨i, x⟩` in the filtered colimit; this is the
normal form of the definition. -/
@[simp]
theorem limitLeg_apply (F : ι ⥤ GrpCat.{u}) (i : ι) (x : F.obj i) :
    limitLeg F i x = GrpCat.FilteredColimits.G.mk F ⟨i, x⟩ := rfl

@[implicit_reducible]
def limitTopology (F : ι ⥤ GrpCat.{u}) [∀ i, TopologicalSpace (F.obj i)] :
    TopologicalSpace (GrpCat.FilteredColimits.G F) :=
  ⨆ i, (inferInstance : TopologicalSpace (F.obj i)).coinduced (limitLeg F i)

/-- The defining equation of the final topology `limitTopology F`, namely the supremum of the
topologies coinduced by the structure maps. -/
theorem limitTopology_def (F : ι ⥤ GrpCat.{u}) [∀ i, TopologicalSpace (F.obj i)] :
    limitTopology F =
      ⨆ i, (inferInstance : TopologicalSpace (F.obj i)).coinduced (limitLeg F i) := rfl

instance instTopologicalSpaceColimit (F : ι ⥤ GrpCat.{u}) [∀ i, TopologicalSpace (F.obj i)] :
    TopologicalSpace (GrpCat.FilteredColimits.G F) :=
  limitTopology F

/-- Each structure map of the inductive system is continuous for the final topology on the limit,
which is the defining property of that topology. -/
theorem continuous_limitLeg (F : ι ⥤ GrpCat.{u}) [∀ i, TopologicalSpace (F.obj i)] (i : ι) :
    Continuous (limitLeg F i) := by
  apply (continuous_def (f := limitLeg F i)).2
  intro U hU
  change @IsOpen _ (limitTopology F) U at hU
  simp only [isOpen_iSup_iff, isOpen_coinduced] at hU
  exact hU i

end

end TopGrp
