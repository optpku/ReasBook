/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_2_SmallPrimes
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_1_Bound
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Size

/-!
# Example 4.4.1 (Shoup §4.4): choosing the small-prime modulus `n := ∏ᵢ nᵢ`

The source (Shoup, §4.4, following the balanced-representative argument of Exercise 4.4.3) explains
how to pick the modulus for the modular-computation method:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 103.








The example introduces no new mathematical object: the family `n₁, …, n_k`, its modulus
`n := ∏ᵢ nᵢ` and the bit-length `len(n)` are the already-owned data of `Ch4.SmallPrimeFamily`
(Assumption 4.4.2), and the entry bound `M'` is `Matrix.Bound` of Assumption 4.4.1 / Exercise
4.4.3. This file therefore carries the source's claims as thin atomic companion theorems:

* (1) the design choice "`n` is just a bit larger than `2M'`", stated on the modulus
  `n := SmallPrimeFamily.modulus F` with `M' := Matrix.Bound m M` the entry bound `m * M ^ 2` of
  Assumption 4.4.1: the concrete capacity form `M' < n`, and the bridge from the source's defining
  equation `M' = M ^ 2 * m`;
* (2) the entry-bound consequence `M' < n` for a nonnegative `M'`, used by Exercise 4.4.3;
* (3) the bit count of the table of all primes of at most 16 bits, bounded by `17` bits per stored
  prime, `Nat.size (∏ p ∈ Nat.primesLE 65536, p) ≤ 17 * 65536`.

## Source figures

The source's numerical illustration is prose, not a formal claim. The evaluation
`Nat.size (∏ p ∈ Nat.primesLE 65536, p) = 94027` shows that this table has more than `90,000`
bits, so, since the balanced reconstruction halves the available range, it supports entry bounds
`M'` of about `94027 / 2`, i.e. up to about `45,000` bits. These figures are recorded here rather
than asserted as an unproved numeral theorem.

The binary length `len(n)` used below is `Nat.size` throughout. Statements only: every theorem-like
proof body is `:= sorry`.
-/

public section

namespace Ch4

/-- Example 4.4.1 (1): the source's design choice for the modulus `n := ∏ᵢ nᵢ`, namely that
`n = SmallPrimeFamily.modulus F` is "just a bit larger than `2M'`", where `M' := Matrix.Bound m M`
is the entry bound `m * M ^ 2` of Assumption 4.4.1. From the design inequality `2 * M' < n` one
gets the concrete capacity statement `M' < n` that the modular computation needs: every integer
`c` with `|c| ≤ M'` then satisfies `|c| < n`, the balanced-range hypothesis of Exercise 4.4.3. This
is a value-level inequality on the modulus, not a bit-length relation. -/
theorem modulus_gt_twice_bound {k : ℕ} {n : Fin k → ℕ} (F : SmallPrimeFamily k n) {m : ℕ} {M : ℤ}
    (h : 2 * Matrix.Bound m M < (F.modulus : ℤ)) : Matrix.Bound m M < (F.modulus : ℤ) :=
  sorry

/-- Example 4.4.1 (1) (bridge): the source's entry bound is literally `M' := M ^ 2 * m`, so the
design inequality `2 * M' < n` for the modulus `n := ∏ᵢ nᵢ` reads as
`2 * (M ^ 2 * m) < n`. This connects the source's defining equation with the named owner
`Matrix.Bound m M`. -/
theorem twice_bound_lt_modulus_iff {k : ℕ} {n : Fin k → ℕ} (F : SmallPrimeFamily k n) {m : ℕ}
    (M : ℤ) : 2 * (M ^ 2 * (m : ℤ)) < (F.modulus : ℤ) ↔ 2 * Matrix.Bound m M < (F.modulus : ℤ) :=
  sorry

/-- Example 4.4.1 (2): the source's workhorse consequence of the design choice. If `n := ∏ᵢ nᵢ`
is larger than `2M'` and the entry bound `M'` is nonnegative (as `Matrix.Bound m M = M ^ 2 * m`
is), then `M' < n`. This is the hypothesis `n > 2 * M'` used by the balanced-representative
uniqueness of Exercise 4.4.3: any integer `c` with `|c| ≤ M'` then satisfies `|c| < n`. -/
theorem lt_modulus_of_twice_lt_modulus {k : ℕ} {n : Fin k → ℕ} (F : SmallPrimeFamily k n) {M' : ℤ}
    (h0 : 0 ≤ M') (h : 2 * M' < (F.modulus : ℤ)) :
    M' < (F.modulus : ℤ) :=
  sorry

/-- Example 4.4.1 (3): the source's table of all primes of at most 16 bits is the canonical
`Nat.primesLE 65536`, whose members are exactly the primes `p ≤ 2 ^ 16`. Each such prime is a factor
below `2 ^ 17`, so the whole table needs fewer than `17` bits per stored prime. The source's
numerical illustration that this table has more than 90,000 bits is prose in the module docstring,
not a numeral assertion here. -/
theorem size_primesLE_sixteen_bits :
    Nat.size (∏ p ∈ Nat.primesLE 65536, p) ≤ 17 * 65536 :=
  sorry


/-- There are 6542 primes of at most 16 bits, and their product has 94027 bits. -/
theorem size_product_sixteen_bit_primes_exact :
    (Nat.primesLE 65536).card = 6542 ∧
    Nat.size (∏ p ∈ Nat.primesLE 65536, p) = 94027 := by
  sorry

theorem product_sixteen_bit_primes_more_than_90000_bits :
    90000 < Nat.size (∏ p ∈ Nat.primesLE 65536, p) := by
  rw [size_product_sixteen_bit_primes_exact.2]
  decide

end Ch4

-- Example 4.4.1: canonical API anchors for the small-prime modulus and its bit length, and for
-- the entry bound `M' = Matrix.Bound m M`. The source's 90,000-bit table and the resulting
-- capacity of about 45,000-bit entries are numerical prose, explained in the module docstring
-- rather than stated as formal inequalities.
#check Nat.primesLE
#check Nat.size
#check Ch4.SmallPrimeFamily
#check Ch4.SmallPrimeFamily.lenModulus
#check Ch4.SmallPrimeFamily.ofFin
#check Matrix.Bound

end
