/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.SInteger

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

def primeClass (𝔭 : HeightOneSpectrum (𝓞 K)) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨𝔭.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using 𝔭.ne_bot)⟩

def finitePrimeClassSubgroup (S : Set (HeightOneSpectrum (𝓞 K))) : Subgroup (ClassGroup (𝓞 K)) :=
  Subgroup.closure (primeClass K '' S)

abbrev SIdealClassGroup (S : Set (HeightOneSpectrum (𝓞 K))) : Type u :=
  ClassGroup (Set.integer S K)

noncomputable def SIdealClassGroup.extend (K : Type u) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : ClassGroup (𝓞 K) →* SIdealClassGroup K S :=
  ClassGroup.extendedHom (𝓞 K) (Set.integer S K)

end NumberField
