/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Sieve
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_3

/-!
# Remark 10.3.7

Source (Shoup, §10.3): in an implementation of algorithm MRS, one would most likely use the
sieve of Eratosthenes (see §5.4) to generate the small primes.

The executable sieve is `Nat.sieve` from Algorithm 5.4.1, and its end state is specified by
`Nat.sieve_flag_one_iff_prime`. Algorithm MRS scans exactly the prime family `Nat.primesLE s`.
The bridge below records that the sieve-generated small primes are precisely the primes used by
the trial-division step of MRS; the reusable statement lives in the owner module
`ReasLib.NumberTheory.Sieve`.
-/

@[expose] public section

open Nat (primesLE)

namespace Ch10

/-
Remark 10.3.7: in an implementation of Algorithm MRS, the small primes `p ≤ s` used by trial
division would most likely be generated with the sieve of Eratosthenes from §5.4; concretely, for
`2 ≤ s`, the sieve end state `Nat.sieve s` marks `p` with flag `1` exactly when `p` belongs to the
prime family `Nat.primesLE s` scanned by `Ch10.mrs`.
-/
#check (ReasLib.NumberTheory.Sieve.primesLE_mem_iff_sieve_flag :
  ∀ {s p : ℕ}, 2 ≤ s → (p ∈ primesLE s ↔ 2 ≤ p ∧ p ≤ s ∧ (Nat.sieve s).flag p = 1))

/-! `Ch10.mrs` is the algorithm whose trial-division step scans the prime family
`Nat.primesLE s`. -/
#check (Ch10.mrs : (n k s : ℕ) → (Fin k → ZMod n) → Bool)

/-! The specification `Ch10.mrs_eq_true_iff` exhibits the scanned prime family `Nat.primesLE s`
on the MRS surface. -/
#check (Ch10.mrs_eq_true_iff :
  ∀ {n k s : ℕ}, 2 ≤ n → 2 ≤ s → ∀ (αs : Fin k → ZMod n),
    (Ch10.mrs n k s αs = true ↔
      n ∈ primesLE s ∨ (Ch10.passesTrialDivision s n ∧ Ch10.millerRabin n k αs = true)))

/-! The §5.4 correctness statement `Nat.sieve_flag_one_iff_prime` describes the sieve end
state. -/
#check (Nat.sieve_flag_one_iff_prime :
  ∀ {n m : ℕ}, 2 ≤ m → m ≤ n → ((Nat.sieve n).flag m = 1 ↔ m.Prime))

end Ch10
