/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_76_Change
public import NumberFields_Keune_2023.Ch15.Definition_15_71
public import Mathlib.RingTheory.Norm.Defs

/-! # Proposition 15.46 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField
open IsDedekindDomain

universe u

namespace NumberField.Modulus

/-- Restricting the Artin value from the compositum M = EF agrees with
applying the Artin map to the local norm from the new base field F. -/
theorem finiteArtinAt_baseChange_norm
    {K M : Type u} [Field K] [Field M] [NumberField K] [NumberField M]
    [Algebra K M] [FiniteDimensional K M]
    (E F : IntermediateField K M) (hEF : E ⊔ F = ⊤)
    [IsAbelianGalois K E] [IsAbelianGalois F M]
    (p : HeightOneSpectrum (𝓞 K)) (r : HeightOneSpectrum (𝓞 F))
    [r.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (r.adicCompletion F)]
    [ContinuousSMul (p.adicCompletion K) (r.adicCompletion F)]
    [IsScalarTower K (p.adicCompletion K) (r.adicCompletion F)]
    [FiniteDimensional (p.adicCompletion K) (r.adicCompletion F)]
    (θ : (p.adicCompletion K)ˣ →* (E ≃ₐ[K] E))
    (θF : (r.adicCompletion F)ˣ →* (M ≃ₐ[F] M))
    (hθ : IsFiniteArtinAt p θ) (hθF : IsFiniteArtinAt r θF) :
    ∀ a : (r.adicCompletion F)ˣ,
      AlgEquiv.restrictNormalHom E ((θF a).restrictScalars K) =
        θ (Units.map (Algebra.norm (p.adicCompletion K)) a) := by
  exact NFLocal.square p r θ θF hθ hθF

end NumberField.Modulus
