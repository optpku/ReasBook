/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_2_ArrayAlgorithm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_2_Bounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_1

/-!
# Exercise 5.4.2: enumerating the primes up to `n` in `O(√n)` auxiliary space

Source (Shoup, §5.4 "The sieve of Eratosthenes", Exercise 5.18):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 134.



The *above algorithm* is the plain sieve of `Ch5.Exercise_5_4_1`, whose array `Nat.Array n` carries a
flag for every index `2, …, n` (size `n`). The exercise asks for a modification of that algorithm: the
auxiliary storage drops to `O(√n)` while the running time is not substantially increased.

This file is the source-facing entry. The reusable interface is in
`Ch5.Exercise_5_4_2_ArrayAlgorithm`: an `SieveAlgorithm` bundles the auxiliary array (`aux`), its size
(`auxSlots`), the enumerated values (`primes`), and the running time (`work`), together with
the enumeration predicate `SieveAlgorithm.ComputesFirstPrimes` and the two contrasting algorithms
`SieveAlgorithm.naive` (the plain sieve, size `n`) and `SieveAlgorithm.segmented` (the answer, size
`⌊√n⌋ + 1`). The asymptotic/constant certificate for the space bound is in
`Ch5.Exercise_5_4_2_Bounds`.

The labelled main claim is `Nat.Exercise_5_4_2`: the segmented algorithm enumerates all primes up to
`n`, with an auxiliary array of size `≤ C · √n`, in at most `C` times the elementary-operation count
of the plain sieve. The companion `Nat.Exercise_5_4_2_spec` exposes the source's three simultaneous
requirements — the space budget, the running-time slack, and the enumeration of the first primes.
-/

@[expose] public section

namespace Nat
/-- Exercise 5.4.2 (1), source clause *space*: with the constant `C` fixed, the segmented sieve's
auxiliary array uses at most `C · √n` slots for every `n ≥ 1`, the source's *"auxiliary array of size
just `O(√n)`"*. This is the space field of the certificate structure `Exercise_5_4_2`; its
existential form is the companion theorem `Exercise_5_4_2_space`. -/
def Exercise_5_4_2_space_def (C : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → (SieveAlgorithm.segmented).auxSlots n ≤ C * n.sqrt

/-- Exercise 5.4.2 (2), source clause *running time*: with the constant `C` fixed, the segmented
sieve performs at most `C` times as many elementary operations as the plain sieve of size `n` for
every `n ≥ 1`, the source's *"without substantially increasing its running time"*. This is the time
field of the certificate structure `Exercise_5_4_2`; its existential form is the companion theorem
`Exercise_5_4_2_time`. -/
def Exercise_5_4_2_time_def (C : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → (SieveAlgorithm.segmented).work n ≤ C * (SieveAlgorithm.naive).work n

/-- Exercise 5.4.2 (3), source clause *enumeration*: for every `n ≥ 1` the segmented sieve emits
exactly the primes up to `n`, the source's *"enumerate all the primes up to `n`"*. This is the
enumeration field of the certificate structure `Exercise_5_4_2`, a `Prop` about the segmented sieve
alone. -/
def Exercise_5_4_2_enumeration_def : Prop :=
  ∀ n : ℕ, 0 < n → (SieveAlgorithm.segmented).ComputesFirstPrimes n

/-- Exercise 5.4.2 (4): the plain sieve of Eratosthenes can be modified so that all primes up to `n`
are enumerated using an auxiliary array of size just `O(√n)`, without substantially increasing its
running time. A certificate bundles the positive constant `C` witnessed by the modification together
with the three source requirements it satisfies: the space budget `Exercise_5_4_2_space_def`, the
running-time slack `Exercise_5_4_2_time_def`, and the prime enumeration
`Exercise_5_4_2_enumeration_def`. The naive algorithm, whose auxiliary array has size `n`, is the
baseline being modified; the space bound also appears as the segment `O(√n)` certificate
`Nat.segmented_auxSlots_const` and its asymptotic counterpart `Nat.segmented_auxSlots_isBigO_sqrt`. -/
structure Exercise_5_4_2 where
  /-- The positive space/time constant of the certificate. -/
  constant : ℕ
  /-- The certificate constant is positive, so it is a genuine `O(√n)` slack. -/
  constant_pos : 0 < constant
  /-- The segmented sieve respects the `C · √n` auxiliary-space budget for every `n ≥ 1`. -/
  space : Exercise_5_4_2_space_def constant
  /-- The segmented sieve runs within `C` times the plain sieve's operations for every `n ≥ 1`. -/
  time : Exercise_5_4_2_time_def constant
  /-- The segmented sieve enumerates exactly the primes up to `n` for every `n ≥ 1`. -/
  enumerates : Exercise_5_4_2_enumeration_def

/-- The small sieve and the live marking block use at most three times √n
slots for n ≥ 1. The common slack below also allows the block overhead. -/
def segmentedCertificate : Exercise_5_4_2 where
  constant := 12
  constant_pos := by decide
  space := sorry
  time := sorry
  enumerates := sorry

/-- Companion for the certificate structure: a certificate `A` of Exercise 5.4.2 is exactly a
positive constant `A.constant` together with the space field `A.space`, the running-time field
`A.time`, and the enumeration field `A.enumerates`. This exposes the source's simultaneous
requirements as a single multi-condition surface for downstream `rw`/`apply`, not only the individual
projections. -/
theorem Exercise_5_4_2_spec (A : Exercise_5_4_2) :
    0 < A.constant ∧ Exercise_5_4_2_space_def A.constant ∧
      Exercise_5_4_2_time_def A.constant ∧ Exercise_5_4_2_enumeration_def :=
  sorry

/-- Existence companion for the certificate structure: the segmented sieve modification admits a
certificate, i.e. some positive constant makes the segmented sieve satisfy the space, running-time,
and enumeration clauses simultaneously. This is the literal existential reading of Exercise 5.4.2. -/
theorem Exercise_5_4_2_exists :
    ∃ C : ℕ, 0 < C ∧
      Exercise_5_4_2_space_def C ∧ Exercise_5_4_2_time_def C ∧ Exercise_5_4_2_enumeration_def :=
  sorry

/-- Existential form of the space clause of Exercise 5.4.2: some positive constant bounds the
segmented sieve's auxiliary array by `C · √n` for every `n ≥ 1`. Companion to the fixed-constant
predicate `Exercise_5_4_2_space_def`. -/
theorem Exercise_5_4_2_space :
    ∃ C : ℕ, 0 < C ∧ Exercise_5_4_2_space_def C :=
  sorry

/-- Existential form of the running-time clause of Exercise 5.4.2: some positive constant bounds the
segmented sieve's elementary-operation count by `C` times the plain sieve's for every `n ≥ 1`.
Companion to the fixed-constant predicate `Exercise_5_4_2_time_def`. -/
theorem Exercise_5_4_2_time :
    ∃ C : ℕ, 0 < C ∧ Exercise_5_4_2_time_def C :=
  sorry

/-- Characterization of the enumeration clause of Exercise 5.4.2: the predicate
`Exercise_5_4_2_enumeration_def` holds exactly when the segmented sieve emits exactly the primes up
to `n` for every `n ≥ 1`. Companion to the fixed-constant predicate
`Exercise_5_4_2_enumeration_def`. -/
theorem Exercise_5_4_2_enumeration_iff :
    Exercise_5_4_2_enumeration_def ↔
      ∀ n : ℕ, 0 < n → (SieveAlgorithm.segmented).ComputesFirstPrimes n :=
  sorry

end Nat

-- Exercise 5.4.2: the algorithm being modified is the plain sieve of `Ch5.Exercise_5_4_1`, whose
-- array `Nat.Array n` holds a flag for every index `2, …, n` — the source's "array of size `n`".
-- The enumeration interface and the two contrasting auxiliary-space budgets follow (plain sieve
-- size `n`, segmented sieve size `√n`).
#check Nat.Array
#check Nat.sieve
#check Nat.sieve_flag_one_iff_prime
#check Nat.SieveAlgorithm
#check Nat.SieveAlgorithm.naive
#check Nat.SieveAlgorithm.segmented
#check Nat.SieveAlgorithm.ComputesFirstPrimes
