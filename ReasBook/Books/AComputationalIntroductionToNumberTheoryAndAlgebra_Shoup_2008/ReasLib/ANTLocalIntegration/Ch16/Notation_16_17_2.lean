/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_17_2_ExponentFactors

/-!
# Notation 16.17.2: gcds and lcms of finite collections via min and max exponents

Source (Shoup, Notation 16.17.2). If `D` is a UFD, greatest common divisors and least common
multiples exist for finite collections of elements, and the existence question reduces to nonzero
`a, b ∈ D`. Writing `a = u * ∏ i, p i ^ e i` and `b = v * ∏ i, p i ^ f i` for units `u`, `v`,
non-associate irreducibles `p i` and non-negative exponents `e i`, `f i`, the products
`∏ i, p i ^ min (e i) (f i)` and `∏ i, p i ^ max (e i) (f i)` are a greatest common divisor and a
least common multiple of `a` and `b`.

Translation. "Is a gcd" and "is an lcm" use the unnormalized relations `IsGCD`, `IsGCDOf` and
`IsLCMOf`, since the source refuses to single out a normalized choice. The explicit prime family
and exponent data are stated for an arbitrary function `p` in the source's displayed form, while
`Ch16.primeFamily` together with `Ch16.exponentLeft`/`Ch16.exponentRight` supplies the concrete
common family of a given nonzero pair (see `Ch16.Notation_16_17_2_ExponentFactors`).
-/

open scoped BigOperators Associated

open Ch16

public section

variable {D : Type u} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]

/-- Notation 16.17.2 (1): in a UFD, every finite collection `f` has a greatest common
divisor. -/
theorem exists_isGCDOf_finset {ι : Type v} [Fintype ι] (f : ι → D) :
    ∃ d : D, Ch16.IsGCDOf f d :=
  sorry

/-- Notation 16.17.2 (2): in a UFD, every finite collection `f` has a least common
multiple. -/
theorem exists_isLCMOf_finset {ι : Type v} [Fintype ι] (f : ι → D) :
    ∃ m : D, Ch16.IsLCMOf f m :=
  sorry

/-- Notation 16.17.2 (3): the existence question for gcds in a UFD reduces to two nonzero
elements: nonzero `a` and `b` have a greatest common divisor. -/
theorem exists_isGCD_of_ne_zero {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ d : D, Ch16.IsGCD a b d :=
  sorry

/-- Notation 16.17.2 (4): the existence question for lcms in a UFD reduces to two nonzero
elements: nonzero `a` and `b` have a least common multiple. -/
theorem exists_isLCM_of_ne_zero {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ m : D, Ch16.IsLCMOf (fun i : Fin 2 ↦ if i = 0 then a else b) m :=
  sorry

/-- Notation 16.17.2 (5): if `a = u * ∏ i, p i ^ e i` and `b = v * ∏ i, p i ^ f i` with
`u`, `v` units and `p` a family of non-associate irreducibles, then
`∏ i, p i ^ min (e i) (f i)` is a greatest common divisor of `a` and `b`. -/
theorem minExponentProduct_isGCD {ι : Type v} [Fintype ι] (p : ι → D) (e f : ι → ℕ) (u v : Dˣ)
    (a b : D) (hp : ∀ i, Irreducible (p i)) (hpna : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ha : a = (u : D) * ∏ i, p i ^ e i) (hb : b = (v : D) * ∏ i, p i ^ f i)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    Ch16.IsGCD a b (Ch16.minExponentProduct p e f) :=
  sorry

/-- Notation 16.17.2 (6): under the hypotheses of `minExponentProduct_isGCD`, the product
`∏ i, p i ^ max (e i) (f i)` is a least common multiple of `a` and `b`. -/
theorem maxExponentProduct_isLCM {ι : Type v} [Fintype ι] (p : ι → D) (e f : ι → ℕ) (u v : Dˣ)
    (a b : D) (hp : ∀ i, Irreducible (p i)) (hpna : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ha : a = (u : D) * ∏ i, p i ^ e i) (hb : b = (v : D) * ∏ i, p i ^ f i)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    Ch16.IsLCMOf (fun i : Fin 2 ↦ if i = 0 then a else b)
      (Ch16.maxExponentProduct p e f) :=
  sorry

section commonFactor

variable [DecidableEq D]

/-- Notation 16.17.2 (7): for nonzero `a` and `b`, the min-exponent product
`∏ i, p i ^ min (e i) (f i)` over the concrete common prime family `Ch16.primeFamily a b` is a
greatest common divisor of `a` and `b`. -/
theorem minPowerProduct_isGCD (a b : D) (ha : a ≠ 0) (hb : b ≠ 0) :
    Ch16.IsGCD a b
      (Ch16.minExponentProduct (Ch16.primeFamily a b)
        (Ch16.exponentLeft a b) (Ch16.exponentRight a b)) :=
  sorry

/-- Notation 16.17.2 (8): for nonzero `a` and `b`, the max-exponent product
`∏ i, p i ^ max (e i) (f i)` over the concrete common prime family `Ch16.primeFamily a b` is a
least common multiple of `a` and `b`. -/
theorem maxPowerProduct_isLCM (a b : D) (ha : a ≠ 0) (hb : b ≠ 0) :
    Ch16.IsLCMOf (fun i : Fin 2 ↦ if i = 0 then a else b)
      (Ch16.maxExponentProduct (Ch16.primeFamily a b)
        (Ch16.exponentLeft a b) (Ch16.exponentRight a b)) :=
  sorry

/-- Factorizations of nonzero `a` and `b` as a unit times the min/max-exponent data over the
concrete common prime family: there are units `u`, `v` with
`a = u * ∏ i, p i ^ e i` and `b = v * ∏ i, p i ^ f i` for the concrete prime family. -/
theorem exists_units_mul_powerProducts (a b : D) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : Dˣ,
      a = (u : D) * ∏ i, Ch16.primeFamily a b i ^ Ch16.exponentLeft a b i ∧
        b = (v : D) * ∏ i, Ch16.primeFamily a b i ^ Ch16.exponentRight a b i :=
  sorry


/-- For example, shared factors are counted on both sides: the concrete
min-exponent product for (2,2) is associated to 2. -/
theorem minPowerProduct_two_two :
    Associated
      (Ch16.minExponentProduct (Ch16.primeFamily (2 : ℤ) 2)
        (Ch16.exponentLeft (2 : ℤ) 2) (Ch16.exponentRight (2 : ℤ) 2)) (2 : ℤ) := sorry

end commonFactor

end
