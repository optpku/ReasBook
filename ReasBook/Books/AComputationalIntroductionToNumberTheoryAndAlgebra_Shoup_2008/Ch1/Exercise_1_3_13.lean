/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.TwoPowLog

/-!
# Exercise 1.3.13

Let `n` be a positive integer and let `2 ^ k` be the highest power of `2` in the set
`S = {1, …, n}`. Then `2 ^ k` divides no other element of `S`.

The set `S` is `Finset.Icc 1 n`, and the highest power of `2` in `S` is `2 ^ Nat.log 2 n`; the
exercise is formalized in `ReasLib.NumberTheory.TwoPowLog` as the iff statement that an element of
`S` is a multiple of `2 ^ Nat.log 2 n` exactly when it equals `2 ^ Nat.log 2 n`, together with the
membership of `2 ^ Nat.log 2 n` in `S`.
-/

/-
Exercise 1.3.13: for a positive integer `n`, the highest power of `2` in `S = {1, …, n}`,
namely `2 ^ Nat.log 2 n`, divides no other element of `S`; that is, for `m ∈ Finset.Icc 1 n`,
`2 ^ Nat.log 2 n ∣ m` holds exactly when `m = 2 ^ Nat.log 2 n`.
-/
#check (Nat.two_pow_log_two_dvd_iff :
  ∀ {n m : ℕ}, 1 ≤ n → m ∈ Finset.Icc 1 n →
    (2 ^ Nat.log 2 n ∣ m ↔ m = 2 ^ Nat.log 2 n))

/-
Exercise 1.3.13: the highest power of `2`, `2 ^ Nat.log 2 n`, is itself an element of
`S = Finset.Icc 1 n` for every positive `n`.
-/
#check (Nat.two_pow_log_two_mem_Icc :
  ∀ {n : ℕ}, 1 ≤ n → 2 ^ Nat.log 2 n ∈ Finset.Icc 1 n)
