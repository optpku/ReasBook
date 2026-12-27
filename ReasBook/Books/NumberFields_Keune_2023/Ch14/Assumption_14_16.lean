/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Remark_16_18
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

open scoped NumberField

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

def IsSufficientLocalNormLevel {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮 : HeightOneSpectrum (𝓞 L))
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal] [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    (t : ℕ) : Prop :=
  t ∈ (𝔭.adicCompletionIntegers K).conductorSet (𝔮.adicCompletion L)

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def HasSufficientLocalNormPowers (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] : Prop :=
  ∀ (𝔭 : HeightOneSpectrum (𝓞 K)), 0 < 𝔪.finiteExponent 𝔭 →
    ∀ (𝔮 : HeightOneSpectrum (𝓞 L)) [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
      [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)],
      IsSufficientLocalNormLevel 𝔭 𝔮 (𝔪.finiteExponent 𝔭)

end Modulus

end NumberField
