/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

universe u

open CategoryTheory

namespace NumberField

namespace PontryaginDual

public structure LocallyCompactAddCommGroup where

  carrier : Type u

  addCommGroup : AddCommGroup carrier

  topologicalSpace : TopologicalSpace carrier

  isTopologicalAddGroup : IsTopologicalAddGroup carrier

  t2 : T2Space carrier

  locallyCompact : LocallyCompactSpace carrier

namespace LocallyCompactAddCommGroup

def of
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A]
    [LocallyCompactSpace A] : LocallyCompactAddCommGroup.{u} where
  carrier := A
  addCommGroup := ‹AddCommGroup A›
  topologicalSpace := ‹TopologicalSpace A›
  isTopologicalAddGroup := ‹IsTopologicalAddGroup A›
  t2 := ‹T2Space A›
  locallyCompact := ‹LocallyCompactSpace A›

instance : CoeSort LocallyCompactAddCommGroup (Type u) where
  coe X := X.carrier

attribute [instance] LocallyCompactAddCommGroup.addCommGroup
  LocallyCompactAddCommGroup.topologicalSpace LocallyCompactAddCommGroup.isTopologicalAddGroup
  LocallyCompactAddCommGroup.t2 LocallyCompactAddCommGroup.locallyCompact

public abbrev addCommGroupStruct (X : LocallyCompactAddCommGroup.{u}) : AddCommGroup X.carrier :=
  X.addCommGroup

public abbrev topology (X : LocallyCompactAddCommGroup.{u}) : TopologicalSpace X.carrier :=
  X.topologicalSpace

public abbrev isTopologicalAddGroupStruct (X : LocallyCompactAddCommGroup.{u}) :
    IsTopologicalAddGroup X.carrier :=
  X.isTopologicalAddGroup

public abbrev t2Space (X : LocallyCompactAddCommGroup.{u}) : T2Space X.carrier :=
  X.t2

public abbrev locallyCompactSpace (X : LocallyCompactAddCommGroup.{u}) :
    LocallyCompactSpace X.carrier :=
  X.locallyCompact

public structure Hom (X Y : LocallyCompactAddCommGroup.{u}) where

  toAddMonoidHom : X →+ Y

  continuous_toFun : Continuous toAddMonoidHom

theorem Hom.ext {X Y : LocallyCompactAddCommGroup.{u}} (f g : X.Hom Y)
    (h : f.toAddMonoidHom = g.toAddMonoidHom) : f = g := by
  cases f; cases g; simp_all

public instance : Category LocallyCompactAddCommGroup.{u} where
  Hom X Y := LocallyCompactAddCommGroup.Hom X Y
  id X := ⟨AddMonoidHom.id X, continuous_id⟩
  comp f g := ⟨g.toAddMonoidHom.comp f.toAddMonoidHom,
    g.continuous_toFun.comp f.continuous_toFun⟩

end LocallyCompactAddCommGroup

instance instLocallyCompactSpaceDiscrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    LocallyCompactSpace X where
  local_compact_nhds x n hn := by
    have hx : x ∈ n := mem_nhds_discrete.mp hn
    refine ⟨{x}, ?_, ?_, isCompact_singleton⟩
    · rw [mem_nhds_discrete]; exact rfl
    · intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact hx

abbrev torsionAbGroupCategory : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := AddCommGrpCat.{u}) (fun A => AddMonoid.IsTorsion A)

abbrev abelianProfiniteAddGrpCategory : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := ProfiniteAddGrp.{u}) (fun G => ∀ a b : G, a + b = b + a)

theorem mem_torsionAbGroupCategory_iff {A : AddCommGrpCat.{u}} :
    (fun B : AddCommGrpCat.{u} => AddMonoid.IsTorsion B) A ↔ AddMonoid.IsTorsion A :=
  Iff.rfl

theorem mem_abelianProfiniteAddGrpCategory_iff {G : ProfiniteAddGrp.{u}} :
    (fun H : ProfiniteAddGrp.{u} => ∀ a b : H, a + b = b + a) G ↔
      ∀ a b : G, a + b = b + a :=
  Iff.rfl

theorem isTorsion_obj_torsionAbGroupCategory (A : torsionAbGroupCategory.{u}) :
    AddMonoid.IsTorsion A.obj :=
  A.property

theorem isComm_obj_abelianProfiniteAddGrpCategory (G : abelianProfiniteAddGrpCategory.{u}) :
    ∀ a b : G.obj, a + b = b + a :=
  G.property

end PontryaginDual

end NumberField
