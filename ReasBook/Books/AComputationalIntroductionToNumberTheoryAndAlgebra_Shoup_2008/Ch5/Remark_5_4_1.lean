/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_1

/-!
# Remark 5.4.1: the sieve of Eratosthenes

Source (Shoup, §5.4 "The sieve of Eratosthenes"). As an application of the prime-divisor bound
(Theorem 5.3.1), the sieve of Eratosthenes generates all primes up to a given bound `n` using an
array `A[2 … n]`, and runs as follows.

```
for k ← 2 to n do A[k] ← 1
for k ← 2 to ⌊√n⌋ do
  if A[k] = 1 then
    i ← 2k
    while i ≤ n do A[i] ← 0, i ← i + k
```

*"When the algorithm finishes, we have `A[k] = 1` if and only if `k` is prime, for `k = 2, …, n`."*

The algorithm and its finite-range correctness specification are owned by `Ch5.Exercise_5_4_1`:
the array `A[2 … n]` is `Nat.Array n`, the initialization is `Nat.Array.init n`, the clearing step
`A[i] ← 0` is `Nat.mark n k`, the main loop with the flag test is `Nat.sieve_loop n k`, the
deterministic end state is `Nat.sieve n`, and the closing sentence is
`Nat.sieve_flag_one_iff_prime`, which carries exactly the source bounds `2 ≤ m ≤ n` and the
biconditional. This remark introduces no second owner; the labeled entry below is the canonical
reuse check of that end-state correctness statement.
-/

@[expose] public section

namespace Nat

/- Remark 5.4.1: the sieve of Eratosthenes. Labeled canonical reuse of the end-state correctness
statement: after running the main loop of `Nat.sieve` up to `⌊√n⌋` on the array initialized by
`Nat.Array.init n`, for every `m` with `2 ≤ m ≤ n` the entry `(Nat.sieve n).flag m` equals the
source's candidate marker `1` if and only if `m` is prime.
*"When the algorithm finishes, we have `A[k] = 1` if and only if `k` is prime, for `k = 2, …, n`."* -/
#check Nat.sieve

/- Remark 5.4.1: canonical end-state correctness theorem of the sieve of Eratosthenes. -/
#check Nat.sieve_flag_one_iff_prime

end Nat
