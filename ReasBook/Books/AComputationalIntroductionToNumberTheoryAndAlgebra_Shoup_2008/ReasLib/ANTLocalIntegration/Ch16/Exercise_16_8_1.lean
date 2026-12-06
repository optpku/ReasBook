/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_8_4

/-!
# Exercise 16.8.1: multiplication by exponent lookup

Source (Shoup, Exercise 16.8.1). Given `α β ∈ Eˣ` with `α = ξ ^ i` and `β = ξ ^ j`, where `ξ`
satisfies `ξ ^ 15 = 1`, the table of powers computes `k := (i + j) mod 15` and then
`α * β = ξ ^ k`.

Translation. Membership in `Eˣ` and table lookup are represented by the exponent equalities; the
exponent winding `ξ ^ 15 = 1` is an explicit hypothesis, so the identity holds for an arbitrary
element of a group (the concrete generator of a finite field is source context carried by `ξ`).
-/

public section

namespace Ch16

/-- Exercise 16.8.1: if `α = ξ ^ i`, `β = ξ ^ j`, and `ξ ^ 15 = 1`, then the product `α * β` is
`ξ ^ k` for the table index `k := (i + j) mod 15`. -/
theorem exercise_16_8_1_mul_eq_pow_mod {G : Type u} [Group G] {ξ α β : G} (i j : ℤ)
    (hα : α = ξ ^ i) (hβ : β = ξ ^ j) (hξ : ξ ^ (15 : ℤ) = 1) :
    α * β = ξ ^ ((i + j) % 15) :=
  sorry

/-- The exponent of `ξ ^ (i + j)` is reduced modulo `15` before table lookup. -/
theorem exercise_16_8_1_pow_mod {G : Type u} [Group G] {ξ : G} (i j : ℤ)
    (hξ : ξ ^ (15 : ℤ) = 1) : ξ ^ (i + j) = ξ ^ ((i + j) % 15) :=
  sorry

end Ch16

namespace ANTLocal.Ch16.FourBit

/-- Multiply two nonzero words by looking up their exponents in the printed
table. Position 0 corresponds to exponent 1, and position 14 to exponent 0
modulo 15 (PDF p. 456). -/
def lookupProduct (a b : BitVec 4) : BitVec 4 :=
  powerTable[(powerTable.idxOf a + powerTable.idxOf b + 1) % 15]!

theorem lookupProduct_correct (a b : BitVec 4) (ha : a ≠ 0) (hb : b ≠ 0) :
    fromBits (lookupProduct a b) = fromBits a * fromBits b := sorry

end ANTLocal.Ch16.FourBit
