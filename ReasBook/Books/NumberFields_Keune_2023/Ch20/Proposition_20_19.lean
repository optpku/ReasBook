/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_19_Idele
public import NumberFields_Keune_2023.Ch20.Proposition_20_12
public import Mathlib.Topology.Constructions

/-! # Proposition 20.11 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

theorem principalIdeleSubgroup_discrete (K : Type u) [Field K] [NumberField K] :
    DiscreteTopology (principalIdeleSubgroup K) :=
  by
    haveI := discreteTopology_principalAdeleSubgroup K
    let f (x : principalIdeleSubgroup K) : AdeleRing.principalSubgroup (𝓞 K) K :=
      ⟨(x.val : AdeleRing (𝓞 K) K), by
        obtain ⟨u,hu⟩ := x.property
        exact ⟨u.val, congrArg Units.val hu⟩⟩
    have hf : Continuous f := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
    have inj : Function.Injective f := fun x y h =>
      Subtype.ext (Units.ext (congrArg Subtype.val h))
    apply discreteTopology_iff_isOpen_singleton_one.mpr
    convert! (isOpen_discrete ({f 1} : Set _)).preimage hf using 1
    ext x
    exact inj.eq_iff.symm

/-- The principal idèles form a discrete subset of the idèle group `J(K)`; set-form companion of
the discreteness theorem `principalIdeleSubgroup_discrete`, for consumers of the `IsDiscrete`
API on subsets. -/
theorem isDiscrete_principalIdeleSubgroup (K : Type u) [Field K] [NumberField K] :
    IsDiscrete ((principalIdeleSubgroup K : Set (IdeleGroup K))) :=
  SetLike.isDiscrete_iff_discreteTopology.mpr (principalIdeleSubgroup_discrete K)

end NumberField
