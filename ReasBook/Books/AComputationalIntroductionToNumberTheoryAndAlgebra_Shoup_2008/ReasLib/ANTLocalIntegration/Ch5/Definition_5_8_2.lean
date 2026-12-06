/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount

/-!
# Definition 5.8.2: the prime count `π(x; d, a)` in a residue class

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4: for `x ∈ ℝ`, `d > 0`
and `a ∈ ℤ`, `π(x; d, a)` is the number of primes `p` up to `x` with `p ≡ a (mod d)`.

The source count is owned here as `Nat.primesInAPZModEq x d hd a`, an `ℕ`-valued cardinal of the
primes `≤ ⌊x⌋₊` satisfying `(p : ℤ) ≡ a [ZMOD d]`. The `ℕ`-indexed count `Nat.primesInAP` in
`Ch5.Theorem_5_8_2_PrimeCount` (filtering by `p ≡ a [MOD d]`) remains the canonical natural-residue
owner; `Nat.primesInAP_zmodEq` ties the two via `(a % (d : ℤ)).toNat`.
-/

namespace Nat

@[expose] public section

/-- `Definition 5.8.2` (data): for `x : ℝ`, `d > 0` and `a : ℤ`, the count `π(x; d, a)` is the
number of primes `p ≤ ⌊x⌋₊` with `(p : ℤ) ≡ a [ZMOD d]`, the source's primes `p` up to `x` with
`p ≡ a (mod d)`. The integer residue class is kept on the ℤ side, and the count is the cardinal of
the filtered finset `Nat.primesLE ⌊x⌋₊`. -/
noncomputable def primesInAPZModEq (x : ℝ) (d : ℕ) (hd : 0 < d) (a : ℤ) : ℕ :=
  ((primesLE ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD d]).card

/-- `Definition 5.8.2` (unfolding): the source count `Nat.primesInAPZModEq x d hd a` is the
cardinal of the primes `≤ ⌊x⌋₊` congruent to `a` modulo `d` over `ℤ`, the normal form for rewriting
`π(x; d, a)` without unfolding its definition. -/
theorem primesInAPZModEq_def (x : ℝ) (d : ℕ) (hd : 0 < d) (a : ℤ) :
    primesInAPZModEq x d hd a =
      ((primesLE ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD d]).card :=
  sorry

/-- `Definition 5.8.2` (membership): a natural number `p` is among the primes counted by
`π(x; d, a)` exactly when `p` is prime, `p ≤ ⌊x⌋₊`, and `(p : ℤ) ≡ a [ZMOD d]`. -/
theorem mem_primesLE_filter_zmodEq {x : ℝ} {d : ℕ} (hd : 0 < d) (a : ℤ) (p : ℕ) :
    p ∈ ((primesLE ⌊x⌋₊).filter fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ a [ZMOD d]) ↔
      p.Prime ∧ p ≤ ⌊x⌋₊ ∧ (p : ℤ) ≡ a [ZMOD d] :=
  sorry

/-- The natural residue `(a % (d : ℤ)).toNat` is congruent to `a` modulo `d` for `d > 0`; this is
the residue bridge relating the `ℕ`-indexed owner `Nat.primesInAP` to the `ℤ`-residue count
`Nat.primesInAPZModEq`. -/
theorem int_emod_zmodEq (hd : 0 < d) (a : ℤ) : ((a % (d : ℤ)).toNat : ℤ) ≡ a [ZMOD d] :=
  sorry

/-- `Definition 5.8.2` (bridge): the source count `π(x; d, a)` with integer residue `a` is the
existing `ℕ`-indexed count `Nat.primesInAP x d r` at the canonical natural representative
`r = (a % (d : ℤ)).toNat` of the residue class, whose congruence to `a` modulo `d` is recorded by
`Nat.int_emod_zmodEq`. -/
theorem primesInAP_zmodEq {x : ℝ} {d : ℕ} (hd : 0 < d) (a : ℤ) :
    primesInAP x d (a % (d : ℤ)).toNat = primesInAPZModEq x d hd a :=
  sorry

/-- `Definition 5.8.2` (degenerate modulus): for `d = 1` every prime is congruent to any integer
`a` modulo `1`, so the residue-class count `π(x; 1, a)` is the ordinary prime count
`Nat.primeCountingReal x`. -/
theorem primesInAPZModEq_one (x : ℝ) (hd : 0 < 1) (a : ℤ) :
    primesInAPZModEq x 1 hd a = primeCountingReal x :=
  sorry

end

end Nat

-- The canonical `ℕ`-valued owner `Nat.primesInAP : ℝ → ℕ → ℕ → ℕ` and its companion API.
#check @Nat.primesInAP
#check @Nat.primesInAP_def
#check @Nat.mem_primesInAP
