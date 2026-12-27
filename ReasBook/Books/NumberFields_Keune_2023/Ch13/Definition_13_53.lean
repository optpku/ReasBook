/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

noncomputable def conductor {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) : Modulus K :=
  Classical.choose (exists_isPrimitive_induces χ)

theorem conductor_dvd {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) : conductor χ ∣ 𝔫 := (Classical.choose_spec (exists_isPrimitive_induces χ)).choose

theorem conductor_spec {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) :
    ∃! χ₀ : DirichletChar K (conductor χ),
      IsPrimitive χ₀ ∧ Induces (conductor_dvd χ) χ₀ χ := by
  obtain ⟨h,ψ,hψ,hi⟩ := Classical.choose_spec (exists_isPrimitive_induces χ)
  refine ⟨ψ, ⟨hψ, hi⟩, ?_⟩
  intro φ hφ
  apply MonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := RayClassGroup.transition_surjective_of_dvd (conductor_dvd χ) a
  exact (DFunLike.congr_fun ((induces_iff_comp_transition _ _ _).1 hφ.2) b).symm.trans
    (DFunLike.congr_fun ((induces_iff_comp_transition _ _ _).1 hi) b)

noncomputable def primitiveCharacter {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) :
    DirichletChar K (conductor χ) :=
  Classical.choose (conductor_spec χ)

theorem primitiveCharacter_isPrimitive {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) :
    IsPrimitive (primitiveCharacter χ) := (Classical.choose_spec (conductor_spec χ)).1.1

theorem primitiveCharacter_induces {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) :
    Induces (conductor_dvd χ) (primitiveCharacter χ) χ := (Classical.choose_spec (conductor_spec χ)).1.2

theorem eq_primitiveCharacter {𝔫 : Modulus K} (χ : DirichletChar K 𝔫)
    {χ₀ : DirichletChar K (conductor χ)} (hp : IsPrimitive χ₀)
    (hi : Induces (conductor_dvd χ) χ₀ χ) : χ₀ = primitiveCharacter χ := (Classical.choose_spec (conductor_spec χ)).2 _ ⟨hp, hi⟩

theorem conductor_eq_of_isPrimitive_induces {𝔫 : Modulus K} (χ : DirichletChar K 𝔫)
    {𝔪 : Modulus K} (h : 𝔪 ∣ 𝔫) {χ₀ : DirichletChar K 𝔪} (hp : IsPrimitive χ₀)
    (hi : Induces h χ₀ χ) : 𝔪 = conductor χ := eq_of_isPrimitive_induces h (conductor_dvd χ) hp (primitiveCharacter_isPrimitive χ) hi (primitiveCharacter_induces χ)

theorem isPrimitive_iff_conductor_eq {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) :
    IsPrimitive χ ↔ conductor χ = 𝔫 := by
  constructor
  · intro hp
    exact (conductor_eq_of_isPrimitive_induces χ (dvd_refl _) hp (Induces.refl _ χ)).symm
  · intro he m h hne
    rintro ⟨ψ,hψ⟩
    obtain ⟨c,hc,φ,hφ,hi⟩ := exists_isPrimitive_induces ψ
    have hcn := dvd_trans hc h
    have hc' := conductor_eq_of_isPrimitive_induces χ hcn hφ (hi.trans hψ)
    rw [he] at hc'
    exact hne (le_antisymm ((le_iff_dvd _ _).2 h) (hc' ▸ (le_iff_dvd _ _).2 hc))

theorem conductor_one {𝔫 : Modulus K} : conductor (1 : DirichletChar K 𝔫) = Modulus.one K :=
  by
    have hp : IsPrimitive (1 : DirichletChar K (1 : Modulus K)) := by
      intro m h hn
      exact (hn (le_antisymm ((le_iff_dvd _ _).2 h) (by rw [← bot_eq_one]; exact bot_le))).elim
    have hi : Induces ((le_iff_dvd (1 : Modulus K) 𝔫).1 (by rw [← bot_eq_one]; exact bot_le))
        (1 : DirichletChar K (1 : Modulus K)) (1 : DirichletChar K 𝔫) := by intro I; rfl
    exact (conductor_eq_of_isPrimitive_induces _ _ hp hi).symm

end Modulus

end NumberField
