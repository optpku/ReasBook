/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_2_SmallPrimes
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Order.Filter.AtTopBot.Basic

open Filter Asymptotics

/-!
# Minimality cost of Assumption 4.4.2: `len(n) = O(ℓ)` and `k = O(ℓ)`

The source (Shoup, §4.4) assumes "we do not use more `nᵢ`'s than are necessary", expressed as the
two asymptotic bounds

* `len(n) = O(ℓ)`, i.e. the bit-length of the modulus `n := ∏ᵢ nᵢ` is big-`O` of the
  entry-bound bit length `ℓ := len(M)` of Assumption 4.4.1, and
* `k = O(ℓ)`, i.e. the number of primes used is big-`O` of `ℓ`.

These are standing assumptions on the pre-computed setup, not theorems about an arbitrary family.
`SmallPrimeCostModel` packages the family varying with `ℓ` together with both bounds, so
downstream users receive them as fields of the chosen setup rather than as unconditional
theorems. `ℓ` is modelled by the filter `atTop`, and `O(·)` reuses the canonical
`Asymptotics.IsBigO` over `ℤ`-valued casts, as elsewhere in this chapter.
-/

public section

namespace Ch4

/-- The source's minimality condition on the number of pre-computed primes: `k = O(ℓ)`, read
as the cardinality `k l` of the index type at the entry-bound bit length `ℓ`. -/
def minimalLengthCost (k : ℕ → ℕ) : Prop :=
  (fun l : ℕ ↦ ((k l : ℕ) : ℤ)) =O[atTop] (fun l : ℕ ↦ (l : ℤ))

/-- The source setup of Assumption 4.4.2: a family of pre-computed small primes
`F l : SmallPrimeFamily (k l) (n l)` varying with the entry-bound bit length `ℓ`, together with
the minimality assumptions `len(n) = O(ℓ)` and `k = O(ℓ)`. The family data `k` and `n` are
explicit noncanonical parameters; the two bounds are Prop-valued fields. -/
structure SmallPrimeCostModel (k : ℕ → ℕ) (n : ∀ l, Fin (k l) → ℕ) : Type where
  /-- The pre-computed family at each bit length `ℓ`, carrying the standing conditions of
  `SmallPrimeFamily`. -/
  family : ∀ l, SmallPrimeFamily (k l) (n l)
  /-- The minimality assumption `len(n) = O(ℓ)`: the bit length `Nat.size (∏ᵢ nᵢ)` of the
  modulus grows at most linearly in the entry-bound bit length `ℓ`. -/
  lenModulus_isBigO :
    (fun l : ℕ ↦ (((family l).lenModulus : ℕ) : ℤ)) =O[atTop] (fun l : ℕ ↦ (l : ℤ))
  /-- The minimality assumption `k = O(ℓ)`: the number of pre-computed primes grows at most
  linearly in the entry-bound bit length `ℓ`. -/
  card_isBigO : minimalLengthCost k

namespace SmallPrimeCostModel

/-- Constructor for the source setup from an explicit family and the two minimality
assumptions. The `family` argument is explicit so it can be passed as `.family` at call sites. -/
def ofFamily (k : ℕ → ℕ) (n : ∀ l, Fin (k l) → ℕ)
    (F : ∀ l, SmallPrimeFamily (k l) (n l))
    (hlen : (fun l : ℕ ↦ (((F l).lenModulus : ℕ) : ℤ)) =O[atTop]
      (fun l : ℕ ↦ (l : ℤ)))
    (hcard : minimalLengthCost k) : SmallPrimeCostModel k n where
  family := F
  lenModulus_isBigO := hlen
  card_isBigO := hcard

/-- Specification of the source setup: the `len(n) = O(ℓ)` bound and the `k = O(ℓ)` bound
hold together for the varying family. -/
theorem spec {k : ℕ → ℕ} {n : ∀ l, Fin (k l) → ℕ} (C : SmallPrimeCostModel k n) :
    (fun l : ℕ ↦ (((C.family l).lenModulus : ℕ) : ℤ)) =O[atTop]
        (fun l : ℕ ↦ (l : ℤ)) ∧
      minimalLengthCost k :=
  ⟨C.lenModulus_isBigO, C.card_isBigO⟩

end SmallPrimeCostModel

end Ch4

end
