/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_54
public import NumberFields_Keune_2023.Ch13.Notation_13_66_Conorm
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField.Modulus

variable {K : Type u} [Field K] [NumberField K]

abbrev conductorOfCharacter (m : Modulus K) (χ : DirichletChar K m) : Modulus K :=
  conductor χ

/-- The conductor of a finite-level character divides its level. -/
theorem conductorOfCharacter_dvd (m : Modulus K) (χ : DirichletChar K m) :
    conductorOfCharacter m χ ∣ m :=
  conductor_dvd χ

/-- The conductor is below the level in the divisibility order. -/
theorem conductorOfCharacter_le (m : Modulus K) (χ : DirichletChar K m) :
    conductorOfCharacter m χ ≤ m :=
  (le_iff_dvd _ _).mpr (conductorOfCharacter_dvd m χ)

/-- Pullback to the ray class limit distinguishes characters at a fixed modulus. -/
theorem rayCharacterPullback_injective (m : Modulus K) :
    Function.Injective (rayCharacterPullback m) := by
  intro χ ψ h
  apply MonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := rayClassLimit.proj_surjective m x
  exact DFunLike.congr_fun h y

/-- Lifting a character along a ray class transition preserves its conductor. -/
theorem conductor_comp_transition {m n : Modulus K} (h : m ≤ n) (χ : DirichletChar K m) :
    conductor (χ.comp (RayClassGroup.transition h)) = conductor χ := by
  let hmn : m ∣ n := (le_iff_dvd m n).mp h
  have hχ : Induces hmn χ (χ.comp (RayClassGroup.transition h)) := by
    intro I
    change χ (RayClassGroup.transition h (RayClassGroup.mk n I)) = _
    exact congrArg χ (RayClassGroup.transition_mk h I)
  exact (conductor_eq_of_isPrimitive_induces _ (dvd_trans (conductor_dvd χ) hmn)
    (primitiveCharacter_isPrimitive χ) (Induces.trans (primitiveCharacter_induces χ) hχ)).symm

/-- The conductor of a representative depends only on its global character. -/
theorem conductor_eq_of_rayCharacterPullback_eq {m n : Modulus K}
    {χ : DirichletChar K m} {ψ : DirichletChar K n}
    (h : rayCharacterPullback m χ = rayCharacterPullback n ψ) :
    conductor χ = conductor ψ := by
  let N := m ⊔ n
  have hm : m ≤ N := le_sup_left
  have hn : n ≤ N := le_sup_right
  have hN : χ.comp (RayClassGroup.transition hm) = ψ.comp (RayClassGroup.transition hn) :=
    rayCharacterPullback_injective N
      ((rayCharacterPullback_comp_transition hm χ).trans
        (h.trans (rayCharacterPullback_comp_transition hn ψ).symm))
  calc
    conductor χ = conductor (χ.comp (RayClassGroup.transition hm)) :=
      (conductor_comp_transition hm χ).symm
    _ = conductor (ψ.comp (RayClassGroup.transition hn)) :=
      congrArg (fun φ : DirichletChar K N ↦ conductor φ) hN
    _ = conductor ψ := conductor_comp_transition hn ψ

/-- Each global character has a representative at a modulus of the field. -/
theorem exists_rayRepresentative (χ : globalRayCharacters K) :
    ∃ (m : Modulus K) (ψ : DirichletChar K m), rayCharacterPullback m ψ = χ.1 :=
  χ.2

/-- The conductor of a global character is the conductor of a representative
at a modulus through which it factors. -/
def globalConductor (χ : globalRayCharacters K) : Modulus K :=
  conductor (Classical.choose (Classical.choose_spec (exists_rayRepresentative χ)))

/-- Any ray class representative computes the same global conductor. -/
theorem globalConductor_eq_of_representative (χ : globalRayCharacters K) {m : Modulus K}
    (ψ : DirichletChar K m) (hψ : rayCharacterPullback m ψ = χ.1) :
    globalConductor χ = conductor ψ := by
  unfold globalConductor
  exact conductor_eq_of_rayCharacterPullback_eq
    ((Classical.choose_spec (Classical.choose_spec (exists_rayRepresentative χ))).trans hψ.symm)

/-- A modulus represents a global character if that character factors at this level. -/
def Represents (m : Modulus K) (χ : globalRayCharacters K) : Prop :=
  χ ∈ conductorSubgroup m

/-- The global conductor represents its character via the primitive representative. -/
theorem represents_globalConductor (χ : globalRayCharacters K) :
    Represents (globalConductor χ) χ := by
  obtain ⟨m, ψ, hψ⟩ := exists_rayRepresentative χ
  have h : Represents (conductor ψ) χ :=
    (mem_conductorSubgroup (conductor ψ) χ).mpr
      ⟨primitiveCharacter ψ,
        (rayCharacterPullback_eq_of_induces (primitiveCharacter_induces ψ)).trans hψ⟩
  exact (globalConductor_eq_of_representative χ ψ hψ).symm ▸ h

/-- A modulus represents a global character exactly when its conductor divides that modulus. -/
theorem represents_iff (m : Modulus K) (χ : globalRayCharacters K) :
    Represents m χ ↔ globalConductor χ ∣ m := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := (mem_conductorSubgroup m χ).mp h
    exact (globalConductor_eq_of_representative χ ψ hψ).symm ▸ conductor_dvd ψ
  · intro h
    exact conductorSubgroup_le h (represents_globalConductor χ)

/-- A modulus represents a finite family if it represents every member. -/
def RepresentsFamily (m : Modulus K) (X : Finset (globalRayCharacters K)) : Prop :=
  ∀ χ ∈ X, Represents m χ

theorem representsFamily_iff (m : Modulus K) (X : Finset (globalRayCharacters K)) :
    RepresentsFamily m X ↔ ∀ χ ∈ X, Represents m χ :=
  Iff.rfl

/-- A modulus represents a subgroup when every element factors at that modulus. -/
def RepresentsSubgroup (m : Modulus K) (X : Subgroup (globalRayCharacters K)) : Prop :=
  ∀ χ ∈ X, Represents m χ

/-- The elements of a finite subgroup as a finite set of global characters. -/
def subgroupFinset (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] : Finset (globalRayCharacters K) :=
  Set.toFinset (X : Set (globalRayCharacters K))

theorem mem_subgroupFinset (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] {χ : globalRayCharacters K} :
    χ ∈ subgroupFinset X ↔ χ ∈ X :=
  Set.mem_toFinset

theorem representsSubgroup_iff (m : Modulus K) (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] :
    RepresentsSubgroup m X ↔ RepresentsFamily m (subgroupFinset X) := by
  constructor
  · intro h χ hχ
    exact h χ ((mem_subgroupFinset X).mp hχ)
  · intro h χ hχ
    exact h χ ((mem_subgroupFinset X).mpr hχ)

/-- The least common multiple of the conductors in a nonempty finite family. -/
def familyConductor (X : Finset (globalRayCharacters K)) (hX : X.Nonempty) : Modulus K :=
  X.sup' hX globalConductor

theorem le_familyConductor (X : Finset (globalRayCharacters K)) (hX : X.Nonempty)
    {χ : globalRayCharacters K} (hχ : χ ∈ X) :
    globalConductor χ ≤ familyConductor X hX :=
  Finset.le_sup' globalConductor hχ

theorem represents_familyConductor (X : Finset (globalRayCharacters K)) (hX : X.Nonempty)
    {χ : globalRayCharacters K} (hχ : χ ∈ X) : Represents (familyConductor X hX) χ :=
  (represents_iff _ _).mpr ((le_iff_dvd _ _).mp (le_familyConductor X hX hχ))

theorem familyConductor_le (X : Finset (globalRayCharacters K)) (hX : X.Nonempty)
    {m : Modulus K} (h : ∀ χ ∈ X, globalConductor χ ≤ m) : familyConductor X hX ≤ m :=
  Finset.sup'_le hX globalConductor h

theorem familyConductor_dvd (X : Finset (globalRayCharacters K)) (hX : X.Nonempty)
    {m : Modulus K} (h : ∀ χ ∈ X, globalConductor χ ∣ m) : familyConductor X hX ∣ m :=
  (le_iff_dvd _ _).mp (familyConductor_le X hX (fun χ hχ ↦ (le_iff_dvd _ _).mpr (h χ hχ)))

theorem familyConductor_dvd_of_represents (X : Finset (globalRayCharacters K))
    (hX : X.Nonempty) {m : Modulus K} (h : RepresentsFamily m X) :
    familyConductor X hX ∣ m :=
  familyConductor_dvd X hX (fun χ hχ ↦ (represents_iff m χ).mp (h χ hχ))

theorem familyConductor_def (X : Finset (globalRayCharacters K)) (hX : X.Nonempty) :
    familyConductor X hX = X.sup' hX globalConductor :=
  rfl

theorem familyConductor_singleton (χ : globalRayCharacters K) :
    familyConductor {χ} ⟨χ, Finset.mem_singleton_self χ⟩ = globalConductor χ :=
  Finset.sup'_singleton globalConductor (b := χ)

theorem familyConductor_mono {X Y : Finset (globalRayCharacters K)} (hXY : X ⊆ Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) : familyConductor X hX ≤ familyConductor Y hY :=
  Finset.sup'_le hX globalConductor (fun _ hχ ↦ le_familyConductor Y hY (hXY hχ))

/-- The conductor of a finite subgroup of global characters. -/
def subgroupConductor (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] : Modulus K :=
  (subgroupFinset X).sup globalConductor

theorem subgroupConductor_def (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] :
    subgroupConductor X = (subgroupFinset X).sup globalConductor :=
  rfl

/-- The subgroup conductor represents every element. -/
theorem represents_subgroupConductor (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] :
    RepresentsSubgroup (subgroupConductor X) X := by
  intro χ hχ
  apply (represents_iff _ _).mpr
  apply (le_iff_dvd _ _).mp
  exact Finset.le_sup (f := globalConductor) ((mem_subgroupFinset X).mpr hχ)

/-- The subgroup conductor divides every modulus that represents its elements. -/
theorem subgroupConductor_le (X : Subgroup (globalRayCharacters K))
    [Fintype (X : Set (globalRayCharacters K))] {m : Modulus K}
    (h : RepresentsSubgroup m X) : subgroupConductor X ≤ m := by
  apply Finset.sup_le
  intro χ hχ
  exact (le_iff_dvd _ _).mpr ((represents_iff m χ).mp (h χ ((mem_subgroupFinset X).mp hχ)))

end NumberField.Modulus
