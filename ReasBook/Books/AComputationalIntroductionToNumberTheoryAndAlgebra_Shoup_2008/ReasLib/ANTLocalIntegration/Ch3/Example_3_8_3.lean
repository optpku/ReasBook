/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_7_2

/-!
# Example 3.8.3: the Fermat "trial and error" primality test

Source (Shoup, §3.4): for `n > 1`, repeat `k` times the following round: choose a non-zero
residue `α ∈ ZMod n`, compute `β = α ^ (n - 1)`, and output "composite" if `β ≠ 1`. If all
rounds pass, output "maybe prime". The loop count `k` and the choice procedure for the residues
`α` are parameters of the algorithm; here they are supplied by a family `ls : Fin k → ZMod n`.

The Lean statements below do not assert the source's converse claim that every composite `n` has a
non-zero residue with `α ^ (n - 1) ≠ 1`. They only record that a failed round gives a sound
compositeness verdict, while a completed run certifies that the chosen residues passed.
-/

public section

namespace Ch3

/-- Example 3.8.3: the Fermat trial-and-error primality test. Given `n : ℕ`, a loop count `k`,
and the chosen residue candidates `ls : Fin k → ZMod n`, the test returns `false` if some round has
`ls i ≠ 0` and `(ls i) ^ (n - 1) ≠ 1` (output "composite"), and returns `true` if every round
passes (output "maybe prime"). A `true` verdict is only a passing certificate and does not by
itself prove that `n` is prime. -/
def fermatTest (n k : ℕ) (ls : Fin k → ZMod n) : Bool :=
  decide (∃ i : Fin k, ls i ≠ 0 ∧ (ls i) ^ (n - 1) ≠ 1) = false

/-- Example 3.8.3: the test outputs "composite" (`false`) exactly when some chosen non-zero
residue fails the Fermat congruence. -/
theorem fermatTest_eq_false_iff_hasWitness (n k : ℕ) (ls : Fin k → ZMod n) :
    fermatTest n k ls = false ↔ ∃ i : Fin k, ls i ≠ 0 ∧ (ls i) ^ (n - 1) ≠ 1 := sorry

/-- Example 3.8.3: the test outputs "maybe prime" (`true`) exactly when every non-zero chosen
residue passes the Fermat congruence. This certifies only that the supplied rounds passed, not
that `n` is prime. -/
theorem fermatTest_eq_true_iff_all_pass (n k : ℕ) (ls : Fin k → ZMod n) :
    fermatTest n k ls = true ↔ ∀ i : Fin k, ls i ≠ 0 → (ls i) ^ (n - 1) = 1 := sorry

/-- Example 3.8.3: a "composite" output of the Fermat test is sound for `n > 1`: it implies
that `n` is not prime. -/
theorem fermatTest_composite_sound {n k : ℕ} (ls : Fin k → ZMod n) (h1 : 1 < n)
    (h : fermatTest n k ls = false) : ¬ n.Prime := sorry

/-- Example 3.8.3: for a prime modulus `n`, every non-zero residue passes the Fermat congruence,
so the test returns "maybe prime" for every supplied residue family. -/
theorem fermatTest_prime {n k : ℕ} (hn : n.Prime) (ls : Fin k → ZMod n) :
    fermatTest n k ls = true := sorry

-- Example 3.8.3: the cited Fermat criterion from Exercise 2.7.2.
#check ZMod.prime_iff_forall_pow_card_sub_one_eq_one

end Ch3
