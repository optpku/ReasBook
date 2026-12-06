/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_1

/-!
# Algorithm 5.4.1: the sieve of Eratosthenes

Source (Shoup, §5.4 "The sieve of Eratosthenes"). Given `n`, the algorithm operates on an array
`A[2 … n]` and runs

```
for k ← 2 to n do A[k] ← 1
for k ← 2 to ⌊√n⌋ do
  if A[k] = 1 then
    i ← 2k
    while i ≤ n do A[i] ← 0, i ← i + k
```

*"When the algorithm finishes, we have `A[k] = 1` if and only if `k` is prime, for `k = 2, …, n`."*

The concrete data and the correctness specification of this algorithm are already owned by
`Ch5.Exercise_5_4_1`; this item is the source-facing entry for the algorithm object itself, so it
introduces no second owner and states the source's algorithm through its existing components.

* The array `A[2 … n]` is the bundled carrier `Nat.Array n`, whose entry `m` is the source's `A[m]`
  (a total `ℕ → ℕ` flag, with out-of-range indices inert).
* The first loop `for k ← 2 to n do A[k] ← 1` is `Nat.Array.init n`.
* The bulk form of the inner clearing loop is `Nat.mark n k`: it performs the whole finite pass of
  `A[i] ← 0` over the multiples `i = 2k, 3k, … ≤ n` at once, clearing exactly the multiples of `k`
  inside `[2, n]` and leaving every other entry untouched. `Nat.mark` therefore records the net
  effect of that loop, not its step-by-step state changes (the existing owner states the
  single-step trace in `Nat.sieve_loop_flag_eq_zero_of_dvd`).
* The main loop `for k ← 2 to ⌊√n⌋ do if A[k] = 1 then …` is `Nat.sieve_loop n k`, whose
  conditional is the source's flag test `A[k] = 1` (not a primality test).
* The deterministic end state on input `n` is `Nat.sieve n`.

The closing sentence of the source — for every `2 ≤ m ≤ n`, the entry `m` of the end state is still
the candidate marker `1` exactly when `m` is prime — is the existing correctness theorem
`Nat.sieve_flag_one_iff_prime`, whose statement carries the source bounds verbatim. The labelled
entry below is the canonical reuse check of that theorem on the end state `Nat.sieve n`; it is not a
second correctness owner. The underlying concrete data (`Nat.Array`, `Nat.mark`, `Nat.sieve_loop`,
`Nat.sieve`) is the existing explicit, computable owner and is not repeated here.
-/

@[expose] public section

namespace Nat

/- Algorithm 5.4.1: the sieve of Eratosthenes on input `n`. After the initialization
`for k ← 2 to n do A[k] ← 1` (`Nat.Array.init n`) and the main loop
`for k ← 2 to ⌊√n⌋ do if A[k] = 1 then A[i] ← 0 for i = 2k, 3k, … ≤ n` (`Nat.sieve_loop n 2`),
the deterministic end state is `Nat.sieve n`. *"When the algorithm finishes, we have `A[k] = 1` if
and only if `k` is prime, for `k = 2, …, n`."* That specification is the existing theorem
`Nat.sieve_flag_one_iff_prime`: for every `m` with `2 ≤ m ≤ n`, `(Nat.sieve n).flag m = 1` exactly
when `m` is prime. -/
#check Nat.sieve

/- Algorithm 5.4.1: end-state correctness of the sieve of Eratosthenes — for every `m` with
`2 ≤ m ≤ n`, `(Nat.sieve n).flag m = 1` if and only if `m` is prime. -/
#check Nat.sieve_flag_one_iff_prime

end Nat

/- The instrumented implementation runs the initialization, flag tests and marking loops. -/
#check Nat.sieveArrayRun
#check Nat.sieveArrayRun_flag_eq
