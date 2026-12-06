/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Remark 12.1.3 (Shoup, §12.1 "The Legendre symbol")

Source: part (v) of Theorem 12.1 is the law of quadratic reciprocity. When `p = q` both
symbols `(p | q)` and `(q | p)` are zero and the statement is trivially true; for `p ≠ q` it is
equivalent to the product form `(p | q) * (q | p) = (-1)^((p-1)/2 * (q-1)/2)`. The two symbols
have the same values if and only if `p ≡ 1 (mod 4)` or `q ≡ 1 (mod 4)`. For a fixed odd prime `q`
this shows that the quadratic residuosity of `q` modulo another odd prime `p` is determined by the
residue class of `p` modulo `q` or modulo `4q`.

Translation dictionary: `(a | b)` is `legendreSym b a`, the exponent `(p-1)/2 * (q-1)/2` is
`p / 2 * (q / 2)` for odd primes, and the congruence `p ≡ 1 (mod 4)` is `p % 4 = 1`. Primality is
carried as `[Fact _ .Prime]`; oddness as explicit hypotheses `≠ 2`. The diagonal `p = q` case is
kept as an explicit disjunct in the "same values" criterion, since both symbols then vanish and
the source's trivial case holds without the mod-`4` condition.
-/

public section

namespace legendreSym

/-! Remark 12.1.3 (1): the law of quadratic reciprocity. Part (v) of Theorem 12.1 is exactly
mathlib's `legendreSym.quadratic_reciprocity'`, which already covers the diagonal `p = q` (both
sides vanish) because of `legendreSym.eq_zero_iff`; for distinct primes it is
`legendreSym.quadratic_reciprocity`. -/
#check @legendreSym.quadratic_reciprocity'
#check @legendreSym.quadratic_reciprocity
#check @legendreSym.eq_zero_iff

/-- Remark 12.1.3 (2): for odd primes `p` and `q`, the Legendre symbols `(q | p)` and `(p | q)`
have the same values if and only if `p ≡ 1 (mod 4)` or `q ≡ 1 (mod 4)`, or `p = q`, in which
case both symbols are `0`. -/
theorem eq_iff_mod_four_eq_one_or_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q p = legendreSym p q ↔ p % 4 = 1 ∨ q % 4 = 1 ∨ p = q :=
  sorry

/-- Remark 12.1.3 (3): for distinct odd primes `p` and `q`, the reciprocity signs disagree,
`(q | p) = -(p | q)`, if and only if `p ≡ 3 (mod 4)` and `q ≡ 3 (mod 4)`. The diagonal `p = q`
is excluded since both symbols are `0` there, so `(q | p) = -(p | q)` holds trivially. -/
theorem eq_neg_iff_mod_four_eq_three {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p = -legendreSym p q ↔ p % 4 = 3 ∧ q % 4 = 3 :=
  sorry

/-- Remark 12.1.3 (4): for a fixed odd prime `q`, the Legendre symbol `(q | p)` is determined by
the residue class of the odd prime `p` modulo `4 * q`: if `(p' : ℤ) ≡ (p : ℤ) (mod 4 * q)`, then
`(q | p') = (q | p)`. The class mod `q` part of the remark is the existing `legendreSym.mod`
periodicity; this statement is the mod-`4q` reading. -/
theorem eq_of_modEq_four_mul {p p' q : ℕ} [Fact p.Prime] [Fact p'.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hp' : p' ≠ 2) (hq : q ≠ 2)
    (h : (4 * q : ℤ) ∣ (p' : ℤ) - (p : ℤ)) :
    legendreSym q p' = legendreSym q p :=
  sorry

/-- For q ≡ 1 modulo 4 the residue class modulo q already determines the symbol. -/
theorem eq_of_modEq_of_prime_one_mod_four {p p' q : ℕ} [Fact p.Prime] [Fact p'.Prime]
    [Fact q.Prime] (hp : p ≠ 2) (hp' : p' ≠ 2) (hq : q % 4 = 1)
    (h : (p' : ℤ) ≡ (p : ℤ) [ZMOD (q : ℤ)]) : legendreSym p' q = legendreSym p q := by sorry

end legendreSym

end
