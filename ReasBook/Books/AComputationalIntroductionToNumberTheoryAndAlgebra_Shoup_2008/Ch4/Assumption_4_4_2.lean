/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Data.List.OfFn

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_1_Bound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_2_SmallPrimes
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_2_Cost

/-!
# Assumption 4.4.2 (Shoup §4.4): the pre-computed small primes and their cost model

The source (Shoup, §4.4 "Speeding up algorithms via modular computation", the standing assumptions
following the balanced-representative argument) fixes the modular-computation setup in four
clauses:

> "Let us assume that we have pre-computed appropriate small primes `n₁, …, n_k`. Further, we
> shall assume that addition and multiplication modulo each `nᵢ` can be done in constant time. …
> Finally, we assume that we do not use more `nᵢ`'s than are necessary, so that `len(n) = O(ℓ)`
> and `k = O(ℓ)`."

with `n := ∏ᵢ nᵢ` the modulus and `ℓ := len(M)` the entry-bound bit length of
Assumption 4.4.1. Clause (1) is the pre-computation of the family with its standing conditions,
clause (2) records the primes and their pairwise coprimality, clause (3) the constant-time modular
arithmetic, and clause (4) the two independent minimality assumptions.

## Translation

* the pre-computed family `n₁, …, n_k` and its modulus `n := ∏ᵢ nᵢ` are the data owner
  `Ch4.SmallPrimeFamily` (foundation module `Ch4.Assumption_4_4_2_SmallPrimes`);
* the constant-time modular-arithmetic assumption is the abstract, non-vacuous predicate
  `Ch4.constantTimeModArith` carried as a field of `Ch4.SmallPrimeFamily`;
* the minimality clause "we do not use more `nᵢ`'s than are necessary" is a standing assumption on
  the chosen setup, formalized by `Ch4.SmallPrimeCostModel` with the two fields
  `lenModulus_isBigO` (`len(n) = O(ℓ)`) and `card_isBigO` (`k = O(ℓ)`) (foundation module
  `Ch4.Assumption_4_4_2_Cost`), with `ℓ` ranging over `atTop` and `len` read as the chapter's
  `Nat.size`, matching `Matrix.lenBound` of `Ch4.Assumption_4_4_1_Bound`.

The four source clauses are recorded as atomic labeled entries `Assumption 4.4.2 (1)`–`(4)`;
clause (4) has two independent top-level claims and is split into the two big-`O` projections.
Clauses (2), (3), and (4) project the fields of their respective owners. Statements only; every
unproven proof body is `:= sorry`.
-/

open Filter Asymptotics

public section

namespace Ch4

/-- Assumption 4.4.2 (1) [the pre-computed family]: the appropriate small primes `n₁, …, n_k`
are pre-computed, i.e. the source's standing assumptions — every `nᵢ` prime, the family
pairwise relatively prime, and constant-time modular arithmetic at each `nᵢ` — give a concrete
`Ch4.SmallPrimeFamily k n`, whose modulus is the source's `n := ∏ᵢ nᵢ`. This exposes the
family data itself, not merely an existential witness; it is a `def` because it returns data. -/
def smallPrimeFamily_exists {k : ℕ} (n : Fin k → ℕ) (hp : ∀ i, Nat.Prime (n i))
    (hc : Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)))
    (ht : ∀ i, constantTimeModArith (n i)) :
    SmallPrimeFamily k n :=
  SmallPrimeFamily.ofFin n hp hc ht

/-- Companion specification for Assumption 4.4.2 (1): the concrete family supplied by
`smallPrimeFamily_exists` carries every standing condition of the source. -/
theorem smallPrimeFamily_exists_spec {k : ℕ} (n : Fin k → ℕ) (hp : ∀ i, Nat.Prime (n i))
    (hc : Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)))
    (ht : ∀ i, constantTimeModArith (n i)) :
    (∀ i, Nat.Prime (n i)) ∧ Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)) ∧
      (∀ i, constantTimeModArith (n i)) :=
  SmallPrimeFamily.spec (smallPrimeFamily_exists n hp hc ht)

/-- Assumption 4.4.2 (2) [primes and pairwise coprimality]: the pre-computed family `n₁, …, n_k`
consists of primes that are pairwise relatively prime, as required for the Chinese remainder
reconstruction. A `Ch4.SmallPrimeFamily k n` supplies exactly these conditions, together with the
concrete modulus `SmallPrimeFamily.modulus = ∏ᵢ nᵢ`. -/
theorem smallPrimeFamily_isPrime_and_coprime {k : ℕ} {n : Fin k → ℕ}
    (F : SmallPrimeFamily k n) :
    (∀ i, Nat.Prime (n i)) ∧ Pairwise (fun i j ↦ Nat.Coprime (n i) (n j)) :=
  ⟨F.isPrime, F.pairwise_coprime⟩

/-- Assumption 4.4.2 (3) [constant-time modular arithmetic]: addition and multiplication modulo each
`nᵢ` can be done in constant time, the source's machine-word heuristic. This is the abstract cost
condition `Ch4.constantTimeModArith (n i)` carried by every member of the family. -/
theorem smallPrimeFamily_constantTimeMod {k : ℕ} {n : Fin k → ℕ}
    (F : SmallPrimeFamily k n) (i : Fin k) :
    constantTimeModArith (n i) :=
  F.constantTimeMod i

/-- Assumption 4.4.2 [minimality setup]: a pre-computed family `F l` varying with the entry-bound
bit length `ℓ`, under the source's minimality assumptions `len(n) = O(ℓ)` and `k = O(ℓ)`. The
family and bounds are inputs, so this constructs the setup instead of asserting a bound for an
arbitrary family. -/
def smallPrimeCostModel (k : ℕ → ℕ) (n : ∀ l, Fin (k l) → ℕ)
    (F : ∀ l, SmallPrimeFamily (k l) (n l))
    (hlen : (fun l : ℕ ↦ (((F l).lenModulus : ℕ) : ℤ)) =O[atTop]
      (fun l : ℕ ↦ (l : ℤ)))
    (hcard : minimalLengthCost k) :
    SmallPrimeCostModel k n :=
  SmallPrimeCostModel.ofFamily k n F hlen hcard

/-- Assumption 4.4.2 (4) [minimality, `len(n) = O(ℓ)`]: under the source's minimality
assumption, the number of primes used is not more than necessary, so the bit length
`len(n) = Nat.size (∏ᵢ nᵢ)` of the modulus `n := ∏ᵢ nᵢ` is big-`O` of the entry-bound bit
length `ℓ := len(M)` of Assumption 4.4.1. This is the first field of the source's
`Ch4.SmallPrimeCostModel` assumption. -/
theorem smallPrimeFamily_lenModulus_isBigO {k : ℕ → ℕ} {n : ∀ l, Fin (k l) → ℕ}
    (C : SmallPrimeCostModel k n) :
    (fun l : ℕ ↦ (((C.family l).lenModulus : ℕ) : ℤ)) =O[atTop]
      (fun l : ℕ ↦ (l : ℤ)) :=
  C.lenModulus_isBigO

/-- Assumption 4.4.2 (4) [minimality, `k = O(ℓ)`]: under the source's minimality assumption,
the count `k` of pre-computed small primes is big-`O` of the entry-bound bit length
`ℓ := len(M)` of Assumption 4.4.1, read as the cardinality of the index type at `ℓ`. This is the
second
`SmallPrimeCostModel` field of the `Ch4.SmallPrimeCostModel` assumption. -/
theorem smallPrimeFamily_card_isBigO {k : ℕ → ℕ} {n : ∀ l, Fin (k l) → ℕ}
    (C : SmallPrimeCostModel k n) :
    minimalLengthCost k :=
  C.card_isBigO


open ANTLocal.IntRAM in
/-- A supplied prime family with the source's product and word-size bounds. -/
structure SourceWordPrimeFamily (ell magnitude wordC wordD sizeC : ℕ) where
  count : ℕ
  moduli : Fin count → ℕ
  family : SmallPrimeFamily count moduli
  product_large : 2 * magnitude < family.modulus
  product_length : bitLength family.modulus ≤ sizeC * ell
  count_bound : count ≤ sizeC * ell
  word_bound : ∀ i, moduli i ≤ wordC * (ell + 1) ^ wordD

open ANTLocal.IntRAM in
/-- The fixed input header contains the precomputed prime words and the
binary coefficient bound. -/
def sourceWordPrimeHeader {ell magnitude wordC wordD sizeC : ℕ}
    (m M : ℕ) (F : SourceWordPrimeFamily ell magnitude wordC wordD sizeC) : List ℤ :=
  (m : ℤ) :: (F.count : ℤ) :: (List.ofFn fun i ↦ (F.moduli i : ℤ)) ++ serialize [(M : ℤ)]

end Ch4

-- Canonical anchors for this item: the data owner and its modulus/bit-length, the constant-time
-- cost predicate, the minimality setup with its two bounds, the `ℓ := len(M)` owner of
-- Assumption 4.4.1, and the asymptotic vocabulary `=O[atTop]` shared with the rest of §4.4.
#check Ch4.SmallPrimeFamily
#check Ch4.SmallPrimeFamily.modulus
#check Ch4.SmallPrimeFamily.modulus_def
#check Ch4.SmallPrimeFamily.lenModulus
#check Ch4.SmallPrimeFamily.lenModulus_def
#check Ch4.SmallPrimeFamily.ofFin
#check Ch4.SmallPrimeFamily.spec
#check Ch4.smallPrimeFamily_exists
#check Ch4.smallPrimeFamily_exists_spec
#check Ch4.constantTimeModArith
#check Ch4.SmallPrimeCostModel
#check Ch4.minimalLengthCost
#check Ch4.smallPrimeCostModel
#check Ch4.SmallPrimeCostModel.ofFamily
#check Ch4.SmallPrimeCostModel.spec
#check Matrix.lenBound
#check Matrix.lenBound_def
#check Asymptotics.IsBigO

end
