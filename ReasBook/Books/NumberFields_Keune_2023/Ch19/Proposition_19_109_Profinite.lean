/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Proposition_19_109_DoubleDual

@[expose] public section

universe u

open CategoryTheory

namespace NumberField.PontryaginDual

def ProfinitelyGenerated (A : Type u) [AddGroup A] [TopologicalSpace A] : Prop :=
  ∀ (ι : Type u) [Fintype ι] (f : ι → A), (AddSubgroup.closure (Set.range f) : Set A).Finite

def Profinite (A : Type u) [TopologicalSpace A] : Prop :=
  CompactSpace A ∧ TotallyDisconnectedSpace A

theorem ProfinitelyGenerated.finite_closure {A : Type u} [AddGroup A] [TopologicalSpace A]
    (hA : ProfinitelyGenerated A) {ι : Type u} [Fintype ι] (f : ι → A) :
    (AddSubgroup.closure (Set.range f) : Set A).Finite :=
  hA ι f

noncomputable def toProfiniteAddGrp (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (hcompact : CompactSpace A)
    (htd : TotallyDisconnectedSpace A) : ProfiniteAddGrp.{u} :=
  ProfiniteAddGrp.of A

public instance torsionTopology (A : torsionAbGroupCategory.{u}) : TopologicalSpace A.obj :=
  ⊥

public abbrev TorsionDual (A : torsionAbGroupCategory.{u}) : Type u :=
  @ContinuousAddMonoidHom A.obj CircleAdd _ _ (torsionTopology A) inferInstance

theorem comm_abelianProfiniteAddGrp (G : abelianProfiniteAddGrpCategory.{u})
    (a b : G.obj.toProfinite.toTop) : a + b = b + a :=
  G.property a b

instance profiniteAddGroup (K : abelianProfiniteAddGrpCategory.{u}) :
    AddGroup K.obj.toProfinite.toTop :=
  K.obj.addGroup

instance profiniteAddCommGroup (K : abelianProfiniteAddGrpCategory.{u}) :
    AddCommGroup K.obj.toProfinite.toTop :=
  { profiniteAddGroup K with add_comm := comm_abelianProfiniteAddGrp K }

public abbrev ProfiniteDual (K : abelianProfiniteAddGrpCategory.{u}) : Type u :=
  @ContinuousAddMonoidHom K.obj.toProfinite.toTop CircleAdd _ _ inferInstance inferInstance

noncomputable instance TorsionDual.instAddCommGroup (A : torsionAbGroupCategory.{u}) :
    AddCommGroup (TorsionDual A) :=
  ContinuousAddMonoidHom.instAddCommGroup A.obj CircleAdd

noncomputable instance TorsionDual.instTopologicalSpace (A : torsionAbGroupCategory.{u}) :
    TopologicalSpace (TorsionDual A) :=
  ContinuousAddMonoidHom.instTopologicalSpace A.obj CircleAdd

noncomputable instance ProfiniteDual.instAddCommGroup (K : abelianProfiniteAddGrpCategory.{u}) :
    AddCommGroup (ProfiniteDual K) :=
  ContinuousAddMonoidHom.instAddCommGroup K.obj.toProfinite.toTop CircleAdd

noncomputable instance ProfiniteDual.instTopologicalSpace
    (K : abelianProfiniteAddGrpCategory.{u}) : TopologicalSpace (ProfiniteDual K) :=
  ContinuousAddMonoidHom.instTopologicalSpace K.obj.toProfinite.toTop CircleAdd

noncomputable def profiniteHomToContinuous {K L : abelianProfiniteAddGrpCategory.{u}}
    (g : K ⟶ L) :
    @ContinuousAddMonoidHom K.obj.toProfinite.toTop L.obj.toProfinite.toTop _ _
      inferInstance inferInstance :=
  (ConcreteCategory.hom g :
    @ContinuousAddMonoidHom K.obj.toProfinite.toTop L.obj.toProfinite.toTop _ _
      inferInstance inferInstance)

noncomputable def profiniteDualObjCharAddHom {K L : abelianProfiniteAddGrpCategory.{u}}
    (f : ProfiniteDual L →ₜ+ ProfiniteDual K) : ProfiniteDual L →+ ProfiniteDual K :=
  f

end NumberField.PontryaginDual
