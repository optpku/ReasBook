/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

noncomputable section

universe u v

open scoped NumberField nonZeroDivisors

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type v} [CommRing R] [IsDedekindDomain R]

def toNonZeroIdeal (𝔭 : HeightOneSpectrum R) : (Ideal R)⁰ :=
  ⟨𝔭.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr 𝔭.ne_bot⟩

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

structure ExtensionCharacter (K L : Type u) [Field K] [Field L] [Algebra K L] where
  /-- The Galois realization of `χ` as a character `Gal(L/K) →* ℂˣ` of the Galois group; under
  Artin reciprocity this is the degree one representation of `Gal(L/K)` with character `χ`. -/
  toGalois : Gal(L/K) →* ℂˣ

  toIdeal : (Ideal (𝓞 K))⁰ → ℂ
  /-- The ideal-theoretic realization of `χ` is completely multiplicative. -/
  map_mul : ∀ 𝔞 𝔟, toIdeal (𝔞 * 𝔟) = toIdeal 𝔞 * toIdeal 𝔟
  /-- The ideal-theoretic realization of `χ` takes the value `1` on the unit ideal. -/
  map_one : toIdeal 1 = 1
  /-- The ideal-theoretic realization of `χ` is bounded by `1` in absolute value; this is the
  condition under which the Euler product defining `𝓛(s, χ, L : K)` and the Dirichlet series
  defining `L(s, χ)` converge absolutely for `1 < re s`. -/
  norm_le_one : ∀ 𝔞, ‖toIdeal 𝔞‖ ≤ (1 : ℝ)

namespace ExtensionCharacter

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- The trivial character `1 ∈ H(L : K)`: the trivial character of `Gal(L/K)` on the Galois side,
and the constant function `1` on the nonzero ideals of `K` on the ideal side. -/
def trivial (K L : Type u) [Field K] [Field L] [Algebra K L] : ExtensionCharacter K L where
  toGalois := 1
  toIdeal := fun _ ↦ 1
  map_mul := by simp
  map_one := rfl
  norm_le_one := by
    intro a
    exact le_of_eq (norm_one : ‖(1 : ℂ)‖ = 1)

/-- The ideal-theoretic realization of the trivial character `1 ∈ H(L : K)` is the constant
function `1` on the nonzero integral ideals of `K`. -/
@[simp]
theorem toIdeal_trivial (𝔞 : (Ideal (𝓞 K))⁰) : (trivial K L).toIdeal 𝔞 = 1 := rfl

/-- The Galois realization of the trivial character `1 ∈ H(L : K)` is the trivial character of
`Gal(L/K)`. -/
@[simp]
theorem toGalois_trivial (σ : Gal(L/K)) : (trivial K L).toGalois σ = 1 := rfl

end ExtensionCharacter

end NumberField
