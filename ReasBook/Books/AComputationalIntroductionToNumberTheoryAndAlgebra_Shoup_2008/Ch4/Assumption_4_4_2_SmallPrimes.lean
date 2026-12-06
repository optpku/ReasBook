/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Size

/-!
# `SmallPrimeFamily`: the pre-computed small primes `n₁, …, n_k` of Assumption 4.4.2

The source (Shoup, §4.4, the standing assumptions following the balanced-representative argument)
fixes a pre-computed family of small primes `n₁, …, n_k`, pairwise relatively prime, whose product
`n := ∏ᵢ nᵢ` is used as the modulus for the modular-computation algorithm. This module owns that
family as data.

## Translation

* the index set `i = 1, …, k` is `Fin k`, so the source's `k` is the cardinality of the index type
  and is related to the bit-length `ℓ` of Assumption 4.4.1 by the minimality assumptions carried in
  the sibling module `Ch4.Assumption_4_4_2_Cost`;
* the family `n : Fin k → ℕ` is a plain function, not an anonymous `{p // p.Prime}` subtype, so the
  primes and their values stay observable data rather than being hidden behind a witness package;
* the modulus `n := ∏ᵢ nᵢ` is the concrete product `SmallPrimeFamily.modulus`, a `ℕ`-valued `def`
  (never `sorry`);
* `len(n)` is the chapter's bit-length `Nat.size (modulus F)`, matching `Matrix.lenBound` of
  `Ch4.Assumption_4_4_1_Bound`.

The three standing conditions (each `nᵢ` is prime; the family is pairwise coprime; addition and
multiplication modulo each `nᵢ` run in constant time) are Prop-valued fields. The family and its
modulus are data and are not deferred.
-/

public section

namespace Ch4

open ANTLocal.IntRAM in
/-- Actual constant-step operations on reduced residues stored in words. -/
def constantTimeModArith (n : ℕ) : Prop :=
  0 < n ∧ ∃ add multiply : Program, ∃ T C d : ℕ, 0 < C ∧
    ∀ a b : ℕ, a < n → b < n →
      ComputesRawWithin add [(n : ℤ), (a : ℤ), (b : ℤ)] [((a + b) % n : ℕ)] (T : ℝ) C d ∧
      ComputesRawWithin multiply [(n : ℤ), (a : ℤ), (b : ℤ)] [((a * b) % n : ℕ)] (T : ℝ) C d

/-- `SmallPrimeFamily k n` bundles the source's pre-computed family `n₁, …, n_k` of Assumption 4.4.2
together with its standing conditions: every `nᵢ` is prime, the family is pairwise coprime, and
addition and multiplication modulo each `nᵢ` run in constant time. This is the data owner: the
family `n : Fin k → ℕ` and its modulus `∏ᵢ nᵢ` are observable, so the object lives in `Type`. The
family is a noncanonical choice and so is an explicit parameter, never an inferred typeclass. -/
structure SmallPrimeFamily (k : ℕ) (n : Fin k → ℕ) : Type where
  /-- Every member of the family is a (small) prime. -/
  isPrime : ∀ i, Nat.Prime (n i)
  /-- The family is pairwise relatively prime, as the Chinese remainder reconstruction requires. -/
  pairwise_coprime : Pairwise (fun i j => Nat.Coprime (n i) (n j))
  /-- Addition and multiplication modulo each `nᵢ` run in constant time. -/
  constantTimeMod : ∀ i, constantTimeModArith (n i)

namespace SmallPrimeFamily

/-- The source's modulus `n := ∏ᵢ nᵢ`, the product of the pre-computed small primes, defined as the
concrete `Fin`-indexed product `∏ i, n i`. -/
def modulus (_F : SmallPrimeFamily k n) : ℕ :=
  ∏ i, n i

/-- Bridge exposing the defining equation of the modulus, so downstream rewriting sees `n := ∏ᵢ nᵢ`
as `∏ i, n i` without unfolding the body by hand. -/
theorem modulus_def (F : SmallPrimeFamily k n) : F.modulus = ∏ i, n i :=
  sorry

/-- The source's `len(n)`, the bit-length of the modulus `n := ∏ᵢ nᵢ`, defined as `Nat.size` of the
modulus in the chapter's reading of `len` (matching `Matrix.lenBound` of Assumption 4.4.1). -/
def lenModulus (F : SmallPrimeFamily k n) : ℕ :=
  Nat.size F.modulus

/-- Bridge exposing the defining equation of `len(n)` as `Nat.size` of the modulus. -/
theorem lenModulus_def (F : SmallPrimeFamily k n) : F.lenModulus = Nat.size F.modulus :=
  sorry

/-- Constructor for a `SmallPrimeFamily` from concrete family data. The first two fields are the
source's concrete hypotheses (each member prime; the family pairwise coprime) and the third is the
abstract constant-time cost condition. There is no instance declaration or registration for this
structure; it is built as an explicit term. -/
def ofFin {k : ℕ} (n : Fin k → ℕ) (hp : ∀ i, Nat.Prime (n i))
    (hc : Pairwise (fun i j => Nat.Coprime (n i) (n j)))
    (ht : ∀ i, constantTimeModArith (n i)) : SmallPrimeFamily k n :=
  ⟨hp, hc, ht⟩

/-- Source-semantic companion bundle exposing the three standing conditions of Assumption 4.4.2
together: every `nᵢ` is prime, the family is pairwise coprime, and modular arithmetic modulo each
`nᵢ` is constant time. This is the `_spec` surface for hypothesis use. -/
theorem spec (F : SmallPrimeFamily k n) :
    (∀ i, Nat.Prime (n i)) ∧ Pairwise (fun i j => Nat.Coprime (n i) (n j)) ∧
      (∀ i, constantTimeModArith (n i)) :=
  ⟨F.isPrime, F.pairwise_coprime, F.constantTimeMod⟩

/-- Projection exposing the primality condition of a single index: `nᵢ` is prime. -/
theorem isPrime_apply (F : SmallPrimeFamily k n) (i : Fin k) : Nat.Prime (n i) :=
  F.isPrime i

/-- Projection exposing pairwise coprimality for distinct indices: `Nat.Coprime (n i) (n j)` when
`i ≠ j`, the hypothesis the Chinese remainder reconstruction needs. -/
theorem coprime_apply (F : SmallPrimeFamily k n) {i j : Fin k} (h : i ≠ j) :
    Nat.Coprime (n i) (n j) :=
  F.pairwise_coprime h

/-- Projection exposing the constant-time modular-arithmetic condition at a single index. -/
theorem constantTimeMod_apply (F : SmallPrimeFamily k n) (i : Fin k) :
    constantTimeModArith (n i) :=
  F.constantTimeMod i

end SmallPrimeFamily

end Ch4

end
