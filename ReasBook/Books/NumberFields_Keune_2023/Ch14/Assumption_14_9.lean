/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

open scoped NumberField

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def HasSufficientlyHighPowers (𝔪 : Modulus K) (N : ℕ) : Prop :=
  ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent 𝔭 → N ≤ 𝔪.finiteExponent 𝔭

end Modulus

end NumberField
