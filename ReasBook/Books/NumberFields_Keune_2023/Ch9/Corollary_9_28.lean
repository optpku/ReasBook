/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Definition_9_20_CharacterGroup

/-! # Corollary 9.18 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace CharacterGroup

noncomputable def productEquiv (A₁ A₂ : Type u) [CommGroup A₁] [CommGroup A₂] :
    characterGroup (A₁ × A₂) ≃* characterGroup A₁ × characterGroup A₂ where
  toFun χ := (χ.comp (MonoidHom.inl A₁ A₂), χ.comp (MonoidHom.inr A₁ A₂))
  invFun p := p.1.coprod p.2
  left_inv χ := by
    apply MonoidHom.ext
    rintro ⟨a, b⟩
    change χ (a, 1) * χ (1, b) = χ (a, b)
    rw [← map_mul]
    simp
  right_inv p := by
    apply Prod.ext
    · apply MonoidHom.ext
      intro a
      change p.1 a * p.2 1 = p.1 a
      simp
    · apply MonoidHom.ext
      intro b
      change p.1 1 * p.2 b = p.2 b
      simp
  map_mul' χ ψ := rfl

theorem productEquiv_fst {A₁ A₂ : Type u} [CommGroup A₁] [CommGroup A₂]
    (χ : characterGroup (A₁ × A₂)) (a₁ : A₁) :
    (productEquiv A₁ A₂ χ).1 a₁ = χ (a₁, 1) := rfl

theorem productEquiv_snd {A₁ A₂ : Type u} [CommGroup A₁] [CommGroup A₂]
    (χ : characterGroup (A₁ × A₂)) (a₂ : A₂) :
    (productEquiv A₁ A₂ χ).2 a₂ = χ (1, a₂) := rfl

theorem productEquiv_symm_apply {A₁ A₂ : Type u} [CommGroup A₁] [CommGroup A₂]
    (χ₁ : characterGroup A₁) (χ₂ : characterGroup A₂) (a₁ : A₁) (a₂ : A₂) :
    (productEquiv A₁ A₂).symm (χ₁, χ₂) (a₁, a₂) = χ₁ a₁ * χ₂ a₂ := rfl

end CharacterGroup
