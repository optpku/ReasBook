/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Data.Multiset.Dedup
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Set
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_3

/-!
# Common prime family and min/max exponent products

Concrete data underlying Notation 16.17.2 for two elements `a`, `b` of an integral-domain UFD:
the common finite family `p` of non-associate irreducibles arising from the factorizations of
`a` and `b`, the exponent families `e`, `f`, and the displayed products
`∏ i, p i ^ min (e i) (f i)` and `∏ i, p i ^ max (e i) (f i)`.

The common index set is the union of the supports after passing to associate classes.
A class has one representative and one multiplicity in each input, including shared
classes. No normalization of the chosen representative is needed.
-/

open scoped BigOperators

public section

namespace Ch16

variable {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [DecidableEq R]
  {a b : R}

/-- The support of the two factorizations after identifying associates. -/
noncomputable def commonPrimeClasses (a b : R) : Finset (Associates R) := by
  classical
  exact ((UniqueFactorizationMonoid.factors a).map Associates.mk).toFinset ∪
    ((UniqueFactorizationMonoid.factors b).map Associates.mk).toFinset

abbrev PrimeFactorIndex (a b : R) : Type u := ↥(commonPrimeClasses a b)

noncomputable instance PrimeFactorIndex.instFintype (a b : R) :
    Fintype (PrimeFactorIndex a b) :=
  (commonPrimeClasses a b).fintypeCoeSort

/-- Choose one representative of each associate class. -/
noncomputable def primeFamily (a b : R) : PrimeFactorIndex a b → R :=
  fun i ↦ Quotient.out i.val

/-- Count the class in the factorization of a, including the classes shared with b. -/
noncomputable def exponentLeft (a b : R) (i : PrimeFactorIndex a b) : ℕ := by
  classical
  exact ((UniqueFactorizationMonoid.factors a).map Associates.mk).count i.val

/-- Count the class in the factorization of b, including the classes shared with a. -/
noncomputable def exponentRight (a b : R) (i : PrimeFactorIndex a b) : ℕ := by
  classical
  exact ((UniqueFactorizationMonoid.factors b).map Associates.mk).count i.val

/-- A pair of units may have empty support. A nonzero nonunit has a factor. -/
theorem primeFactorIndex_nonempty (hab : (a ≠ 0 ∧ ¬ IsUnit a) ∨ (b ≠ 0 ∧ ¬ IsUnit b)) :
    Nonempty (PrimeFactorIndex a b) := sorry

theorem primeFamily_irreducible (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ i, Irreducible (primeFamily a b i) := sorry

theorem primeFamily_not_associated (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ i j, i ≠ j → ¬ Associated (primeFamily a b i) (primeFamily a b j) := sorry

variable {ι : Type v} [Fintype ι]

/-- The min-exponent product `∏ i, p i ^ min (e i) (f i)` of a finite family. -/
noncomputable def minExponentProduct (p : ι → R) (e f : ι → ℕ) : R :=
  ∏ i, p i ^ min (e i) (f i)

/-- The max-exponent product `∏ i, p i ^ max (e i) (f i)` of a finite family. -/
noncomputable def maxExponentProduct (p : ι → R) (e f : ι → ℕ) : R :=
  ∏ i, p i ^ max (e i) (f i)

/-- The min-exponent product unfolds to the source's displayed finite product. -/
theorem minExponentProduct_def (p : ι → R) (e f : ι → ℕ) :
    minExponentProduct p e f = ∏ i, p i ^ min (e i) (f i) :=
  sorry

/-- The max-exponent product unfolds to the source's displayed finite product. -/
theorem maxExponentProduct_def (p : ι → R) (e f : ι → ℕ) :
    maxExponentProduct p e f = ∏ i, p i ^ max (e i) (f i) :=
  sorry

end Ch16

end

namespace Ch16

variable {D : Type u} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
  {ι : Type v} [Fintype ι]

/-- From `a = u * ∏ i, p i ^ e i`, `b = v * ∏ i, p i ^ f i` with units `u`, `v` and
non-associate irreducibles `p i`, the product `∏ i, p i ^ min (e i) (f i)` is a greatest common
divisor of `a` and `b` (Shoup, Notation 16.17.2). -/
theorem minExponentProduct_isGCD (p : ι → D) (e f : ι → ℕ) (u v : Dˣ) (a b : D)
    (hp : ∀ i, Irreducible (p i)) (hpna : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ha : a = (u : D) * ∏ i, p i ^ e i) (hb : b = (v : D) * ∏ i, p i ^ f i)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    IsGCD a b (minExponentProduct p e f) :=
  sorry

/-- Under the hypotheses of `minExponentProduct_isGCD`, the product `∏ i, p i ^ max (e i) (f i)`
is a least common multiple of `a` and `b` (Shoup, Notation 16.17.2). -/
theorem maxExponentProduct_isLCM (p : ι → D) (e f : ι → ℕ) (u v : Dˣ) (a b : D)
    (hp : ∀ i, Irreducible (p i)) (hpna : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ha : a = (u : D) * ∏ i, p i ^ e i) (hb : b = (v : D) * ∏ i, p i ^ f i)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    IsLCMOf (fun i : Fin 2 ↦ if i = 0 then a else b) (maxExponentProduct p e f) :=
  sorry

end Ch16
