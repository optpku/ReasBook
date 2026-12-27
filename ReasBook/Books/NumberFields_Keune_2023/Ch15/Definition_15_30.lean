/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Definition_15_30_InfinitePrimes
public import NumberFields_Keune_2023.Ch10.Definition_10_56_Primes
public import Mathlib.RingTheory.DedekindDomain.SInteger

@[expose] public section

noncomputable section

namespace NumberField

open IsDedekindDomain

variable (K : Type u) [Field K] [NumberField K]

def infinitePrimes (K : Type u) [Field K] [NumberField K] : Set (Prime K) :=
  Prime.infinite K '' InfinitePrimeSet K

def IsSaturated (S : Set (Prime K)) : Prop :=
  infinitePrimes K ⊆ S

theorem infinitePrimes_def :
    infinitePrimes K = Prime.infinite K '' InfinitePrimeSet K :=
  rfl

end NumberField
