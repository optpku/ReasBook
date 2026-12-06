/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Finset.Sort
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_1_PrimeUnits

/-!
# Assumption 15.2.1: the smoothness parameter and the prime units of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*. The discrete logarithm algorithm uses a
"smoothness parameter" `y`; its choice is discussed later, and for now only `y < p` is assumed. The
algorithm takes an enumeration `p₁, …, p_k` of the primes up to `y` and sets

> `πᵢ := [pᵢ]_p ∈ Z_p^*`   for `i = 1, …, k`.

Translation. The standing bound is the named predicate `Ch15.isSmoothnessParameter p y`. The
enumeration "primes up to `y`" is mathlib's finite set `Nat.primesLE y`, whose members are exactly
the primes `≤ y`. The increasing enumeration `p₁, …, p_k` is the canonical `orderEmbOfFin`
sequence `selectionPrime`, so the source index `i = 1, …, k` is the zero-based index
`i : Fin (Nat.primesLE y).card`. The residue `[pᵢ]_p` in the unit group of `ZMod p` is the atom
`Ch15.primeUnit`; each enumerated prime is mapped to the unit `selectionPi p y hp hy i`, whose
coercion `selectionPi_coe` recovers the source display inside `ZMod p`.
-/

public section

namespace Ch15

/-- Assumption 15.2.1 (1): the source prime `pᵢ` at index `i : Fin (Nat.primesLE y).card`, the
`i`-th prime in the increasing enumeration of the primes up to the smoothness parameter `y`. -/
noncomputable def selectionPrime (y : ℕ) (i : Fin (Nat.primesLE y).card) : ℕ :=
  (Nat.primesLE y).orderEmbOfFin rfl i

/-- Companion for the indexed prime family: the indexed prime `pᵢ` lies in `Nat.primesLE y`. -/
theorem selectionPrime_mem (y : ℕ) (i : Fin (Nat.primesLE y).card) :
    selectionPrime y i ∈ Nat.primesLE y :=
  sorry

/-- Companion for the indexed prime family: the indexed prime `pᵢ` is at most the
smoothness parameter `y`. -/
theorem selectionPrime_le (y : ℕ) (i : Fin (Nat.primesLE y).card) :
    selectionPrime y i ≤ y :=
  sorry

/-- Companion for the indexed prime family: the indexed prime `pᵢ` is prime. -/
theorem selectionPrime_prime (y : ℕ) (i : Fin (Nat.primesLE y).card) :
    (selectionPrime y i).Prime :=
  sorry

/-- Companion for the indexed prime family: the indexed prime `pᵢ` is coprime to `p`, since it
is prime and `pᵢ ≤ y < p`. -/
theorem selectionPrime_coprime (p y : ℕ) (hp : p.Prime) (hy : isSmoothnessParameter p y)
    (i : Fin (Nat.primesLE y).card) : Nat.Coprime (selectionPrime y i) p :=
  sorry

/-- Assumption 15.2.1 (2): the source unit `πᵢ := [pᵢ]_p ∈ Z_p^*`, for `i = 1, …, k`
(zero-based `i : Fin (Nat.primesLE y).card`), built from the `i`-th prime
`pᵢ = selectionPrime y i`, and the residue is realised as a unit via the coprimality supplied by
the source bound `y < p` (`selectionPrime_coprime`; only that proof body is deferred). -/
noncomputable def selectionPi (p y : ℕ) (hp : p.Prime) (hy : isSmoothnessParameter p y)
    (i : Fin (Nat.primesLE y).card) : (ZMod p)ˣ :=
  primeUnit p (selectionPrime y i) (selectionPrime_coprime p y hp hy i)

/-- Companion for the indexed prime family: the source display `πᵢ = [pᵢ]_p`, read inside
`ZMod p`. -/
theorem selectionPi_coe (p y : ℕ) (hp : p.Prime) (hy : isSmoothnessParameter p y)
    (i : Fin (Nat.primesLE y).card) :
    (selectionPi p y hp hy i : ZMod p) = (selectionPrime y i : ZMod p) :=
  sorry

end Ch15

end

-- Assumption 15.2.1: reused canonical owners and the retained source-facing owners. "The primes up
-- to `y`" is the finite set `Nat.primesLE y`, characterized by `Nat.mem_primesLE`; the enumeration
-- `p₁, …, p_k` is `Ch15.selectionPrime`, and `πᵢ = [pᵢ]_p` is `Ch15.selectionPi`, displayed by
-- `Ch15.selectionPi_coe`.
