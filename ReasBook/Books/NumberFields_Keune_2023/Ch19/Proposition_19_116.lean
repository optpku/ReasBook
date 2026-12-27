/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Proposition_19_116_Comparison
public import Mathlib.Topology.Algebra.PontryaginDual

/-! # Proposition 19.86 · Keune, *Number Fields* -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace NumberField.PontryaginDual

variable {I : Type u} [Preorder I] (A : I ⥤ AddCommGrpCat.{u})
  [∀ i, Finite (A.obj i)] [∀ i, TopologicalSpace (A.obj i)] [∀ i, DiscreteTopology (A.obj i)]

/-- The compatible family map is an additive topological isomorphism for a discrete colimit. -/
theorem colimit_character_iso (c : Cocone A) (hc : IsColimit c)
    [TopologicalSpace c.pt] [DiscreteTopology c.pt] :
    ∃ e : AdditiveDual c.pt ≃ₜ+ ColimitCharacter.compatibleCharacters A,
      ∀ χ, e χ = ColimitCharacter.family A c χ := by
  let e := AddEquiv.ofBijective (ColimitCharacter.family A c) (ColimitCharacter.family_bijective A c hc)
  have cont : Continuous (ColimitCharacter.family A c) := by
    apply Continuous.subtype_mk (continuous_pi ?_)
    intro i
    exact ContinuousAddMonoidHom.continuous_comp_left
      (⟨(c.ι.app i).hom, continuous_of_discreteTopology⟩ : A.obj i →ₜ+ c.pt)
  exact ⟨{ Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) cont with map_add' := e.map_add }, fun _ => rfl⟩

/-- A finite abelian group has only finitely many characters into the additive circle:
composition with the circle exponential embeds them into its usual Pontryagin dual. -/
theorem finite_additiveDual (G : Type u) [AddCommGroup G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] : Finite (AdditiveDual G) := by
  let f (χ : AdditiveDual G) : PontryaginDual (Multiplicative G) :=
    { toFun := fun x => AddCircle.toCircle (χ x.toAdd)
      map_one' := by change AddCircle.toCircle (χ 0) = 1; rw [map_zero, AddCircle.toCircle_zero]
      map_mul' := fun x y => by
        change AddCircle.toCircle (χ (x.toAdd + y.toAdd)) = _
        rw [map_add, AddCircle.toCircle_add]
      continuous_toFun := continuous_of_discreteTopology }
  apply Finite.of_injective f
  intro χ ψ h
  ext x
  exact AddCircle.injective_toCircle one_ne_zero (congrArg (fun τ => τ (Multiplicative.ofAdd x)) h)

/-- In particular the character group of the direct limit is profinite. -/
theorem colimit_character_profinite (c : Cocone A) (hc : IsColimit c)
    [TopologicalSpace c.pt] [DiscreteTopology c.pt] :
    Profinite (AdditiveDual c.pt) := by
  obtain ⟨e, _⟩ := colimit_character_iso A c hc
  letI (i : I) : Finite (AdditiveDual (A.obj i)) := finite_additiveDual (A.obj i)
  exact ⟨inferInstance, e.toHomeomorph.symm.totallyDisconnectedSpace⟩

end NumberField.PontryaginDual
