/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Remark 2.10.4: the criterion `-1` quadratic residue mod `p` and primes `≡ 1 (mod 4)`

The source remark observes (§2.8.4) that the fact that `-1` is a quadratic residue modulo an odd
prime `p` only if `p ≡ 1 (mod 4)` can be used to show that there are infinitely many such primes.
This is the informal preamble to Theorem 2.35 ("there are infinitely many primes `p ≡ 1 (mod 4)`").

The residue language `-1` is a quadratic residue modulo `p` is the canonical mathlib predicate
`IsSquare (-1 : ZMod p)`, and the congruence `p ≡ 1 (mod 4)` is `p % 4 = 1` (equivalently
`p ≡ 1 [MOD 4]`). Both component facts are already owned by mathlib
(`ZMod.exists_sq_eq_neg_one_iff` and `Nat.infinite_setOf_prime_modEq_one`), so the labelled
declarations below are thin, source-faithful bridges to those canonical owners rather than new
primitive objects.
-/

public section

open Nat

/-- Remark 2.10.4 (1): if `-1` is a quadratic residue modulo an odd prime `p`, then `p ≡ 1 (mod 4)`;
equivalently, the residue `p % 4 = 3` is excluded. This is the source's "only if" direction,
realized through the canonical owner `ZMod.mod_four_ne_three_of_sq_eq_neg_one`. -/
theorem negOne_quadraticResidue_imp_modFourNeThree {p : ℕ} (hp : Nat.Prime p)
    (h : IsSquare (-1 : ZMod p)) : p % 4 ≠ 3 :=
  sorry

/-- Remark 2.10.4 (2): for an odd prime `p`, `-1` is a quadratic residue modulo `p` if and only if
`p ≡ 1 (mod 4)`, i.e. `p % 4 = 1`. For odd `p` only the residues `1` and `3` occur mod `4`, so the
source's "`p ≡ 1 (mod 4)`" phrasing is exactly this `_iff`. -/
theorem negOne_quadraticResidue_iff_modFourEqOne {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 :=
  sorry

/-- Remark 2.10.4 (3): there are infinitely many primes `p ≡ 1 (mod 4)`. This is the infinitude
conclusion of the remark, realized by specializing the canonical owner
`Nat.infinite_setOf_prime_modEq_one` to `k = 4`. -/
theorem infinite_primes_oneModFour : Set.Infinite {p : ℕ | Nat.Prime p ∧ p ≡ 1 [MOD 4]} :=
  sorry

/-! Canonical owners used by this remark, recorded for reuse:

* `ZMod.exists_sq_eq_neg_one_iff` — `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`.
* `ZMod.mod_four_ne_three_of_sq_eq_neg_one` — the one-directional necessary form.
* `Nat.infinite_setOf_prime_modEq_one` — infinitely many primes `≡ 1 [MOD k]`.
* `Nat.frequently_atTop_modEq_one` — the `∃ᶠ p in atTop` surface of the same fact.
* `Nat.exists_prime_gt_modEq_one` — arbitrarily large primes `≡ 1 [MOD k]`.
* `ZMod.euler_criterion` — Euler's criterion, the tool cited in the surrounding source. -/

#check ZMod.exists_sq_eq_neg_one_iff
#check ZMod.mod_four_ne_three_of_sq_eq_neg_one
#check Nat.infinite_setOf_prime_modEq_one
#check Nat.frequently_atTop_modEq_one
#check Nat.exists_prime_gt_modEq_one
#check ZMod.euler_criterion
