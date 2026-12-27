/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

noncomputable section

universe u

open scoped NumberField

open IsDedekindDomain

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

def localizationAt (P : Set (MaximalSpectrum (𝓞 K))) : Subalgebra (𝓞 K) K :=
  Set.integer
    ((HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField K)).symm '' P)ᶜ K

end NumberField
