/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Proposition 16.4 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField
open IsDedekindDomain

universe u

namespace NumberField

/-- Transport a completion Artin map using the base-field embedding and the
identification of the local Galois groups. -/
def transportArtinMapToLocalExtension
    {F E F' E' : Type u} [Field F] [Field E] [Field F'] [Field E']
    [Algebra F E] [Algebra F F'] [Algebra F' E']
    (θ : F'ˣ →* Gal(E'/F')) (e : Gal(E'/F') ≃* Gal(E/F)) : Fˣ →* Gal(E/F) :=
  e.toMonoidHom.comp (θ.comp (Units.map (algebraMap F F').toMonoidHom))

theorem localArtinMap_eq_of_same_completed_extension
    (F E K₁ L₁ K₂ L₂ : Type u)
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K₁] [Field L₁] [NumberField K₁] [NumberField L₁]
    [Algebra K₁ L₁] [IsAbelianGalois K₁ L₁]
    [Field K₂] [Field L₂] [NumberField K₂] [NumberField L₂]
    [Algebra K₂ L₂] [IsAbelianGalois K₂ L₂]
    (p₁ : HeightOneSpectrum (𝓞 K₁)) (q₁ : HeightOneSpectrum (𝓞 L₁))
    (p₂ : HeightOneSpectrum (𝓞 K₂)) (q₂ : HeightOneSpectrum (𝓞 L₂))
    [q₁.asIdeal.LiesOver p₁.asIdeal] [q₂.asIdeal.LiesOver p₂.asIdeal]
    [Algebra (p₁.adicCompletion K₁) (q₁.adicCompletion L₁)]
    [Algebra (p₂.adicCompletion K₂) (q₂.adicCompletion L₂)]
    [Algebra F (p₁.adicCompletion K₁)] [Algebra F (p₂.adicCompletion K₂)]
    (θ₁ : (p₁.adicCompletion K₁)ˣ →* Gal((q₁.adicCompletion L₁)/(p₁.adicCompletion K₁)))
    (θ₂ : (p₂.adicCompletion K₂)ˣ →* Gal((q₂.adicCompletion L₂)/(p₂.adicCompletion K₂)))
    (e₁ : Gal((q₁.adicCompletion L₁)/(p₁.adicCompletion K₁)) ≃* Gal(E/F))
    (e₂ : Gal((q₂.adicCompletion L₂)/(p₂.adicCompletion K₂)) ≃* Gal(E/F))
    (ψ₁ ψ₂ : (T : Type u) → [Field T] → [Algebra F T] → [FiniteDimensional F T] →
      [IsAbelianGalois F T] → Fˣ →* Gal(T/F))
    (hψ₁ : LocalField.IsArtinFamily F ψ₁) (hψ₂ : LocalField.IsArtinFamily F ψ₂)
    (hθ₁ : transportArtinMapToLocalExtension θ₁ e₁ = ψ₁ E)
    (hθ₂ : transportArtinMapToLocalExtension θ₂ e₂ = ψ₂ E) :
    transportArtinMapToLocalExtension θ₁ e₁ = transportArtinMapToLocalExtension θ₂ e₂ :=
  hθ₁.trans ((LocalField.eq_of_isArtinFamily hψ₁ hψ₂ E).trans hθ₂.symm)

end NumberField
