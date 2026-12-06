/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_3
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Remark 16.17.1: the gcd and lcm of two elements from their prime-power factorizations

Source (Shoup, Remark 16.17.1, following Definition 16.17.3). Let `D` be a UFD and let `a, b ∈ D`
be nonzero. Write `a = u * ∏ i, p i ^ e i` and `b = v * ∏ i, p i ^ f i`, where `u` and `v` are
units, the `p i` are pairwise non-associate irreducibles and `e i, f i` are non-negative
integers. Then `∏ i, p i ^ min (e i) (f i)` is a greatest common divisor of `a` and `b`, and
`∏ i, p i ^ max (e i) (f i)` is a least common multiple of `a` and `b`.

Translation. The family `p₁, …, p_r` of the source is an arbitrary finite index type `ι`; every
`p i` is assumed prime and the `p i` are pairwise non-associate (in a UFD, non-associate
irreducibles are prime, and `Prime` is the canonical mathlib predicate for them). The source's
hypothesis `a, b ≠ 0` is recorded explicitly as `ha0` and `hb0`. The consequences `r ≥ 1` and
the nonzero products `∏ i, p i ^ min (e i) (f i)`, `∏ i, p i ^ max (e i) (f i)` follow from the
factorizations with prime `p i` and units `u`, `v`; they are not separate hypotheses.
"is a greatest common divisor / least common multiple" is the relation `Ch16.IsGCDOf` /
`Ch16.IsLCMOf` of Definition 16.17.3 applied to the two-element family `![a, b]`; no normalized
representative is chosen. The explicit products `∏ i, p i ^ min (e i) (f i)` and
`∏ i, p i ^ max (e i) (f i)` are the data of the statement and are never hidden behind an
existence quantifier.
-/

open Finset Ch16

public section

variable {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  {ι : Type v} [Fintype ι]

/-- The two-element family `![a, b]` of the source, as an argument of
`Definition 16.17.3`'s `IsGCDOf` and `IsLCMOf`. -/
abbrev twoElementFamily (a b : R) : Fin 2 → R := fun i ↦ if i = 0 then a else b

/-- **Remark 16.17.1 (1)**: if `a = u * ∏ i, p i ^ e i` and `b = v * ∏ i, p i ^ f i` with `u`, `v`
units, `p i` pairwise non-associate primes and `e i, f i` non-negative integers, and `a` and `b`
are nonzero, then `∏ i, p i ^ min (e i) (f i)` is a greatest common divisor of `a` and `b`. -/
theorem remark_16_17_1_gcd_eq_prod_min (u v : R) (p : ι → R) (e f : ι → ℕ) (a b : R)
    (hpprime : ∀ i, Prime (p i))
    (hpairwise : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (hu : IsUnit u) (hv : IsUnit v)
    (ha : a = u * ∏ i, p i ^ e i) (hb : b = v * ∏ i, p i ^ f i)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    IsGCDOf (twoElementFamily a b) (∏ i, p i ^ min (e i) (f i)) :=
  sorry

/-- **Remark 16.17.1 (2)**: under the factorization hypotheses of clause (1), the product
`∏ i, p i ^ max (e i) (f i)` is a least common multiple of the nonzero elements `a` and `b`. -/
theorem remark_16_17_1_lcm_eq_prod_max (u v : R) (p : ι → R) (e f : ι → ℕ) (a b : R)
    (hpprime : ∀ i, Prime (p i))
    (hpairwise : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (hu : IsUnit u) (hv : IsUnit v)
    (ha : a = u * ∏ i, p i ^ e i) (hb : b = v * ∏ i, p i ^ f i)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    IsLCMOf (twoElementFamily a b) (∏ i, p i ^ max (e i) (f i)) :=
  sorry

end
