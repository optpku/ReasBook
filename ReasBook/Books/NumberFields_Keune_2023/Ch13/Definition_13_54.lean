/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53
public import NumberFields_Keune_2023.Ch20.Remark_20_51_RayClassSystem

@[expose] public section

noncomputable section

universe u

namespace NumberField.Modulus

variable {K : Type u} [Field K] [NumberField K]

/-- The subgroup of global characters represented at the modulus `m`. -/
def conductorSubgroup (m : Modulus K) : Subgroup (globalRayCharacters K) :=
  (levelRayCharacters m).comap (globalRayCharacters K).subtype

/-- Membership in the subgroup means that the global character factors
through the projection to the ray class group at `m`. -/
theorem mem_conductorSubgroup (m : Modulus K) (χ : globalRayCharacters K) :
    χ ∈ conductorSubgroup m ↔
      ∃ ψ : DirichletChar K m, rayCharacterPullback m ψ = χ.1 :=
  Iff.rfl

/-- Pulling back through a transition gives the same character on the ray class limit. -/
theorem rayCharacterPullback_comp_transition {m n : Modulus K} (h : m ≤ n)
    (ψ : DirichletChar K m) :
    rayCharacterPullback n (ψ.comp (RayClassGroup.transition h)) = rayCharacterPullback m ψ := by
  apply MonoidHom.ext
  intro x
  change ψ (RayClassGroup.transition h (rayClassLimit.proj n x)) =
    ψ (rayClassLimit.proj m x)
  rw [rayClassLimit.proj_compat h x]

/-- The character subgroups are increasing in the divisibility order of moduli. -/
theorem conductorSubgroup_le {m n : Modulus K} (h : m ∣ n) :
    conductorSubgroup m ≤ conductorSubgroup n := by
  intro χ hχ
  obtain ⟨ψ, hψ⟩ := (mem_conductorSubgroup m χ).mp hχ
  have hmn := (le_iff_dvd m n).mpr h
  exact (mem_conductorSubgroup n χ).mpr
    ⟨ψ.comp (RayClassGroup.transition hmn), (rayCharacterPullback_comp_transition hmn ψ).trans hψ⟩

/-- An induced character represents the same character of the ray class limit. -/
theorem rayCharacterPullback_eq_of_induces {m n : Modulus K} {h : m ∣ n}
    {ψ : DirichletChar K m} {χ : DirichletChar K n} (hχ : Induces h ψ χ) :
    rayCharacterPullback m ψ = rayCharacterPullback n χ := by
  have hmn := (le_iff_dvd m n).mpr h
  apply MonoidHom.ext
  intro x
  obtain ⟨I, hI⟩ := RayClassGroup.mk_surjective n (rayClassLimit.proj n x)
  change ψ (rayClassLimit.proj m x) = χ (rayClassLimit.proj n x)
  rw [← rayClassLimit.proj_compat hmn x, ← hI, RayClassGroup.transition_mk]
  exact (hχ I).symm

/-- A global character lies in `H_m(K)` exactly when it has a primitive
representative whose conductor divides `m`. -/
theorem mem_conductorSubgroup_iff_conductor_dvd (m : Modulus K) (χ : globalRayCharacters K) :
    χ ∈ conductorSubgroup m ↔
      ∃ (c : Modulus K) (ψ : DirichletChar K c), IsPrimitive ψ ∧
        rayCharacterPullback c ψ = χ.1 ∧ c ∣ m := by
  constructor
  · intro hχ
    obtain ⟨ψ, hψ⟩ := (mem_conductorSubgroup m χ).mp hχ
    exact ⟨conductor ψ, primitiveCharacter ψ, primitiveCharacter_isPrimitive ψ,
      (rayCharacterPullback_eq_of_induces (primitiveCharacter_induces ψ)).trans hψ,
      conductor_dvd ψ⟩
  · rintro ⟨c, ψ, _, hψ, hcm⟩
    exact conductorSubgroup_le hcm ((mem_conductorSubgroup c χ).mpr ⟨ψ, hψ⟩)

end NumberField.Modulus
