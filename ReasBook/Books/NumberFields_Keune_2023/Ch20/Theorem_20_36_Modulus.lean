/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

structure Modulus (K : Type u) [Field K] where

  finitePart : Ideal (𝓞 K)

  finitePart_ne_bot : finitePart ≠ ⊥

  infinitePart : Set (InfinitePlace K)

namespace Modulus

variable {K : Type u} [Field K]

def ofIdeal (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : Modulus K where
  finitePart := I
  finitePart_ne_bot := hI
  infinitePart := ∅

def one (K : Type u) [Field K] : Modulus K where
  finitePart := ⊤
  finitePart_ne_bot := bot_ne_top.symm
  infinitePart := ∅

section NumberField

variable [NumberField K]

open scoped Classical in

noncomputable def finiteExponent (𝔪 : Modulus K) (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ℕ :=
  (Associates.mk p.asIdeal).count (Associates.mk 𝔪.finitePart).factors

end NumberField

end Modulus

end NumberField
