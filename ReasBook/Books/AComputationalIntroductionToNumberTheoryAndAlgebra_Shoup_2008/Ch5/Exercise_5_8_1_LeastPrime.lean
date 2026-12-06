/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The least prime in an arithmetic progression

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4
("Primes in arithmetic progressions"): the paragraph preceding Theorem 5.23 speaks of *"the least
prime `p ≡ a (mod d)`"*. Dirichlet's theorem (mathlib's `Nat.forall_exists_prime_gt_and_modEq`,
`Mathlib.NumberTheory.LSeries.PrimesInAP`) provides the underlying infinitude, so for `d ≥ 2` and
`a` coprime to `d` the set of primes `p ≡ a (mod d)` is nonempty and the least such prime is a
well-defined natural number.

This module owns that chosen datum as `Nat.leastPrimeInAP`, defined as the well-ordering infimum
`sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]}` of the residue-class primes. It is a reusable primitive
for §5.5.4/§5.6 (the quantitative bound of Theorem 5.23, and the conjectural bounds of
Exercises 5.24 and 5.25); its defining content is exposed through `leastPrimeInAP_spec` and the
companion projections rather than through the bare `sInf` witness.
-/

namespace Nat

@[expose] public section

/-- The least prime in an arithmetic progression: the smallest prime `p` with `p ≡ a (mod d)`,
read as the well-ordering infimum `sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]}` of the residue-class
primes `p ≡ a (mod d)`. It is `noncomputable` because the infimum is. For the degenerate cases
(for example `d = 0`, or `a` not coprime to `d`) the set of primes is empty and `sInf ∅ = 0`, so the
mathematical content is carried by the specification `leastPrimeInAP_spec`, which applies under the
source hypotheses `2 ≤ d` and `a.Coprime d`. -/
noncomputable def leastPrimeInAP (d a : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD d]}

/-- Specification of `Nat.leastPrimeInAP`: under the source hypotheses `2 ≤ d` and `a.Coprime d`,
the least prime `p ≡ a (mod d)` is itself prime, lies in the residue class `p ≡ a (mod d)`, and is
minimal — every prime `q ≡ a (mod d)` satisfies `leastPrimeInAP d a ≤ q`. This exhausts the source
meaning of *"the least prime `p ≡ a (mod d)`"*; downstream statements should rely on this
specification rather than on the underlying `sInf` witness. -/
theorem leastPrimeInAP_spec {d a : ℕ} (hd : 2 ≤ d) (ha : a.Coprime d) :
    (leastPrimeInAP d a).Prime ∧ leastPrimeInAP d a ≡ a [MOD d] ∧
      ∀ q : ℕ, q.Prime → q ≡ a [MOD d] → leastPrimeInAP d a ≤ q :=
  sorry

/-- The least prime in an arithmetic progression is prime. Source-shaped projection of
`leastPrimeInAP_spec` for the quantity *"the least prime `p ≡ a (mod d)`"*. -/
theorem leastPrimeInAP_prime {d a : ℕ} (hd : 2 ≤ d) (ha : a.Coprime d) :
    (leastPrimeInAP d a).Prime :=
  sorry

/-- The least prime in an arithmetic progression lies in the residue class: `leastPrimeInAP d a`
is congruent to `a` modulo `d`. Source-shaped projection of `leastPrimeInAP_spec`. -/
theorem leastPrimeInAP_modEq {d a : ℕ} (hd : 2 ≤ d) (ha : a.Coprime d) :
    leastPrimeInAP d a ≡ a [MOD d] :=
  sorry

/-- Minimality of the least prime in an arithmetic progression: every prime `q ≡ a (mod d)` is at
least `leastPrimeInAP d a`. Source-shaped projection of `leastPrimeInAP_spec`, and the tool for
transporting an upper bound on `leastPrimeInAP d a` to every prime in the class. -/
theorem leastPrimeInAP_le {d a q : ℕ} (hq : q.Prime) (hqa : q ≡ a [MOD d]) :
    leastPrimeInAP d a ≤ q :=
  sorry

/-- Universal characterisation of `Nat.leastPrimeInAP`: a natural number `p` equals
`leastPrimeInAP d a` exactly when `p` is a prime in the residue class `p ≡ a (mod d)` below every
other such prime. This is the membership/minimality interface for downstream statements that need
to recognise the least prime rather than merely bound it. -/
theorem leastPrimeInAP_iff {d a p : ℕ} (hd : 2 ≤ d) (ha : a.Coprime d) :
    leastPrimeInAP d a = p ↔ p.Prime ∧ p ≡ a [MOD d] ∧
      ∀ q : ℕ, q.Prime → q ≡ a [MOD d] → p ≤ q :=
  sorry

end

end Nat
