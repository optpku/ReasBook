/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt

/-!
# Exercise 5.4.1: correctness of the sieve of Eratosthenes

Source (Shoup, §5.4 "The sieve of Eratosthenes"): the algorithm uses an array `A[2 … n]` and runs

```
for k ← 2 to n do A[k] ← 1
for k ← 2 to ⌊√n⌋ do
  if A[k] = 1 then
    i ← 2k
    while i ≤ n do A[i] ← 0, i ← i + k
```

*"When the algorithm finishes, we have `A[k] = 1` if and only if `k` is prime, for `k = 2, …, n`."*
Exercise 5.4.1 (stated as Exercise 5.17 in the source prose) asks for a detailed proof of this
correctness claim.

Representation. The array `A` is the explicit function `Array n` of this file, matching the source's
`A[2 … n]` index-by-index; the total map `sieve n` is the deterministic end state of the
pseudo-code (initialization, then the marking loop `2 ≤ k ≤ √n` over the running array, defined by
well-founded recursion on the loop index). Concrete data is therefore fully explicit: both
`Array n` and `sieve n` are plain computable definitions, not existential or `sorry`-backed.
Only the
proof obligations — the parameter lemmas and the correctness theorems — are deferred.

The source's proof decomposes into the two facts below.

* The bulk-clearing step reflects the arithmetic fact (source Exercise 1.2 / Theorem 5.4 setup): a
  composite `m` in `[2, n]` is divisible by some prime `p ≤ √n`. In mathlib this is the
  smallest-prime-factor bound `Nat.minFac_sq_le_self : minFac m ^ 2 ≤ m`, whose square root gives
  `minFac m ≤ √m ≤ √n` (`Nat.exists_prime_dvd_le_sqrt`), plus `Nat.minFac_prime` / `Nat.minFac_dvd`
  giving the prime divisor (`Nat.exists_prime_dvd_of_not_prime`).
* The main-loop induction gives the invariant recorded below: at the start of iteration `k` the
  running state `sievePrefix n k` marks `m` with `1` exactly when `m` has no prime
  factor `< k` (`Nat.sieve_invariant_mp` and `Nat.sieve_invariant_mpr`); the induction step is
  `Nat.sieve_step_of_le_sqrt`, whose inner-loop trace is the companion pair
  `Nat.sieve_loop_flag_eq_zero_of_dvd` (cleared multiples strictly larger than `k`) and
  `Nat.sieve_loop_not_dvd_of_flag_ne_zero`. Combining the invariant at `k = ⌊√n⌋ + 1` with the
  prime-divisor bound yields the final correctness statement `Nat.sieve_flag_one_iff_prime`.
-/

public section

namespace Nat

/-- The sieve array of the source, indexed by the integers `2, …, n`. Entry `m` is `1` while `m` is
still a candidate (the source's `A[m] = 1`) and `0` once a prime factor has cleared it
(`A[m] = 0`). The array is an explicit function rather than an existential package, so its
computational content is visible and `sieve n` below computes on it; the carrier is bundled so that
interfaces speak about `Array n` instead of a bare Hom-type. -/
structure Array (n : ℕ) where
  /-- The flag carried at index `m ∈ [2, n]`, the source's `A[m]`. -/
  flag : ℕ → ℕ

/-- The initial array of the source's first loop `for k ← 2 to n do A[k] ← 1`: every index is set
to `1`, so the sieve starts with all integers flagged as candidate primes. -/
def Array.init (n : ℕ) : Array n where
  flag _ := 1

/-- The bulk-clearing step of the source's inner loop: `A[m]` is set to `0` when `m ∈ [2, n]` is a
multiple of `k` at least `2k`, and is left unchanged otherwise, i.e. `A[i] ← 0` for `i = 2k, 3k, … ≤ n` and all
other entries are untouched. -/
def mark (n k : ℕ) (A : Array n) : Array n where
  flag m := if 2 * k ≤ m ∧ m ≤ n ∧ k ∣ m then 0 else A.flag m

/-- The main marking loop `for k ← 2 to ⌊√n⌋ do if A[k] = 1 then (clear the multiples of k)`,
starting from the running array `A` at loop index `k`. The condition `A[k] = 1` is the source's
`if A[k] = 1`; it holds exactly when no prime `< k` has cleared index `k`, so the conditional is
preserved faithfully rather than replaced by a primality test. Defined by well-founded recursion on
the remaining index `√n + 1 - k`, with the base case `k > √n` returning `A`. -/
def sieve_loop (n k : ℕ) (A : Array n) : Array n :=
  if h : k ≤ n.sqrt then
    sieve_loop n (k + 1) (if A.flag k = 1 then mark n k A else A)
  else A
termination_by n.sqrt + 1 - k
decreasing_by omega

/-- The end state of the sieve of Eratosthenes on input bound `n`: initialize the array to all `1`
and run the marking loop for `k = 2, …, ⌊√n⌋`. This is the explicit total function computed by the
source's pseudo-code. -/
def sieve (n : ℕ) : Array n :=
  sieve_loop n 2 (Array.init n)

/-- Running state immediately before index k is processed. -/
def sievePrefix (n k : ℕ) : Array n :=
  (List.range (min k (n.sqrt + 1) - 2)).foldl
    (fun a i ↦ if a.flag (i + 2) = 1 then mark n (i + 2) a else a)
    (Array.init n)

/-- The sieve executes one write for each initialization or visited marked index and one
flag test per outer iteration. The array includes two unused slots for direct indexing. -/
def sieveArrayRun (n : ℕ) : _root_.Array ℕ × ℕ := Id.run do
  let mut a := _root_.Array.replicate (n + 1) (1 : ℕ)
  let mut work := a.size
  for k in [2:n.sqrt + 1] do
    work := work + 1
    if a[k]! = 1 then
      for j in [2:n / k + 1] do
        a := a.set! (j * k) 0
        work := work + 1
  return (a, work)

/-- The instrumented array run implements the same flag updates as the mathematical sieve. -/
theorem sieveArrayRun_flag_eq (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (sieveArrayRun n).1[m]! = (sieve n).flag m :=
  sorry

/-- Companion constructor for the array carrier: the source's array is completely determined by its
per-index flags. -/
@[ext]
theorem Array.ext {n : ℕ} {A B : Array n} (h : ∀ m, A.flag m = B.flag m) : A = B :=
  sorry

/-- Companion projection lemma for `Array.init`, exposing the source's first loop
`A[k] ← 1` at the level of flags. -/
theorem Array.init_flag (n : ℕ) (m : ℕ) : (Array.init n).flag m = 1 :=
  sorry

/-- Companion projection lemma for `mark`, exposing the source's `A[i] ← 0` rule: the flag at `m` is
cleared exactly for the multiples `m ∈ [2k, n]` of `k`, and is unchanged elsewhere. -/
theorem mark_flag (n k m : ℕ) (A : Array n) :
    (mark n k A).flag m = if 2 * k ≤ m ∧ m ≤ n ∧ k ∣ m then 0 else A.flag m :=
  sorry

/-- Supporting arithmetic fact (source Exercise 1.2): a composite `m` with `2 ≤ m` has a prime
divisor. The source phrases this as *"a composite number `k` between `2` and `n` must be
divisible by a prime that is at most `√n`"*; only the existence-of-a-prime-divisor half is stated
here, with the size bound placed in `Nat.exists_prime_dvd_le_sqrt`. -/
theorem exists_prime_dvd_of_not_prime {m : ℕ} (hm : 2 ≤ m) (_ : ¬ m.Prime) :
    ∃ p, p.Prime ∧ p ∣ m :=
  sorry

/-- Supporting bound: the prime divisor supplied by the previous fact can be taken of size at most
the square root of the bound. A composite `m ≤ n` has `minFac m ^ 2 ≤ m ≤ n`, hence
`minFac m ≤ √n`, so no prime larger than `√n` needs to be reached by the marking loop beyond
`⌊√n⌋`. This is the explicit square-root form of the source's "at most `√n`". -/
theorem exists_prime_dvd_le_sqrt_of_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hcomp : ¬ m.Prime) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p ≤ n.sqrt :=
  sorry

/-- A flag-1 step at k clears all of its strict multiples, and later steps never restore them. -/
theorem sieve_loop_flag_eq_zero_of_dvd {n k m : ℕ} (A : Array n) (hk : 2 ≤ k)
    (hkroot : k ≤ n.sqrt) (hkm : k < m) (hmn : m ≤ n) (hmk : k ∣ m)
    (hflag : A.flag k = 1) :
    (sieve_loop n k A).flag m = 0 :=
  sorry

/-- A surviving strict multiple is impossible when the marking step at k was executed. -/
theorem sieve_loop_not_dvd_of_flag_ne_zero {n k m : ℕ} (A : Array n) (hk : 2 ≤ k)
    (hkroot : k ≤ n.sqrt) (hkm : k < m) (hmn : m ≤ n) (hflag : A.flag k = 1)
    (halive : (sieve_loop n k A).flag m ≠ 0) :
    ¬ k ∣ m :=
  fun hmk ↦ halive (sieve_loop_flag_eq_zero_of_dvd A hk hkroot hkm hmn hmk hflag)

/-- Main-loop induction step: the source's induction advances the invariant from iteration `k` to
iteration `k + 1`. If the running array at the start of iteration `k` marks exactly the reachable
indices `j ∈ [k, n]` with no prime factor `< k` — a single-index hypothesis on `m` alone would be
false, since `A` may be inconsistent at `k` and `m` — then the update step
`if A[k] = 1 then mark n k A else A` preserves that state one index further, provided
`2 ≤ k ≤ √n`. The conditional `A[k] = 1` is the source's `if A[k] = 1`; the induction consumes the
prime-divisor bound at the end of the loop. -/
theorem sieve_step_of_le_sqrt {n k m : ℕ} (A : Array n) (hk : 2 ≤ k) (hkroot : k ≤ n.sqrt)
    (hm : k + 1 ≤ m) (hmn : m ≤ n)
    (hA : ∀ j, k ≤ j → j ≤ n →
      (A.flag j = 1 ↔ ∀ p, p.Prime → p < k → ¬ p ∣ j)) :
    (if A.flag k = 1 then mark n k A else A).flag m = 1 ↔
      ∀ p, p.Prime → p < k + 1 → ¬ p ∣ m :=
  sorry

/-- The marking step leaves non-multiples untouched: for `2 ≤ k` and an index `m ∈ [2, n]` that is
not a multiple of `k`, `mark n k A`
keeps the previous flag of `A`. This is the source's inner loop
`while i ≤ n do A[i] ← 0, i ← i + k`, which only writes to the multiples of `k`. -/
theorem mark_flag_of_not_dvd {n k m : ℕ} {A : Array n} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hndvd : ¬ k ∣ m) :
    (mark n k A).flag m = A.flag m :=
  sorry

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 133. Lean references include `Nat.sieve_invariant_mpr`.




 -/
theorem sieve_invariant_mp {n k m : ℕ} (hk : 2 ≤ k) (hkroot : k ≤ n.sqrt + 1)
    (hm : k ≤ m) (hmn : m ≤ n) :
    (sievePrefix n k).flag m = 1 →
      ∀ p, p.Prime → p < k → ¬ p ∣ m :=
  sorry

/-- Main-loop invariant, converse direction: conversely, if `m ∈ [k, n]` has no prime factor less
than `k`, then the running state `sievePrefix n k` still marks it as a candidate
(`= 1`). Together with `Nat.sieve_invariant_mp` this is the source's "if and only if" invariant at
the start of iteration `k`, over the concrete state reached from `Array.init n`. -/
theorem sieve_invariant_mpr {n k m : ℕ} (hk : 2 ≤ k) (hkroot : k ≤ n.sqrt + 1)
    (hm : k ≤ m) (hmn : m ≤ n) :
    (∀ p, p.Prime → p < k → ¬ p ∣ m) →
      (sievePrefix n k).flag m = 1 :=
  sorry

/-- Exercise 5.4.1: *"When the algorithm finishes, we have `A[k] = 1` if and only if `k` is prime,
for `k = 2, …, n`."* For every `m` with `2 ≤ m ≤ n`, the end state `(sieve n).flag m` of the
source's algorithm is `1` exactly when `m` is prime. The final step specializes the main-loop
invariant at `k = ⌊√n⌋ + 1` and closes the composite case with the prime-divisor bound
`Nat.exists_prime_dvd_le_sqrt`. -/
theorem sieve_flag_one_iff_prime {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (sieve n).flag m = 1 ↔ m.Prime :=
  sorry

end Nat

-- Shared vocabulary of this item, re-exported for downstream items (notably `Exercise 5.4.2`): the
-- concrete sieve array `Nat.Array n`, the algorithm's end state `Nat.sieve n`, and the correctness
-- theorem `Nat.sieve_flag_one_iff_prime`.
#check Nat.Array
#check Nat.sieve
#check Nat.sieve_flag_one_iff_prime
