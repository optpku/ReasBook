/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch6.Exercise_6_67_Localization
public import NumberFields_Keune_2023.Ch6.Notation_6_49
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import Mathlib.RingTheory.LocalProperties.Semilocal

@[expose] public section

noncomputable section

universe u

open scoped NumberField

open IsDedekindDomain

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def dividingPrimes (𝔪 : Modulus K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {p | p.asIdeal ∣ 𝔪.finitePart}

def localization (𝔪 : Modulus K) : Subalgebra (𝓞 K) K :=
  IsDedekindDomain.localizationAt 𝔪.dividingPrimes K

end Modulus

end NumberField
