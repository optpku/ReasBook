/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import NumberFields_Keune_2023.Ch10.Definition_10_56_Primes

@[expose] public section

namespace NumberField

open IsDedekindDomain

variable {K : Type u} [Field K]

abbrev InfinitePrimeSet (K : Type u) [Field K] : Set (InfinitePlace K) := Set.univ

abbrev sInfinity (K : Type u) [Field K] [NumberField K] : Set (Prime K) :=
  Prime.infinite K '' InfinitePrimeSet K

theorem infinitePrimeSet_def {K : Type u} [Field K] :
    InfinitePrimeSet K = (Set.univ : Set (InfinitePlace K)) :=
  rfl

theorem sInfinity_def {K : Type u} [Field K] [NumberField K] :
    sInfinity K = Prime.infinite K '' InfinitePrimeSet K :=
  rfl

end NumberField
