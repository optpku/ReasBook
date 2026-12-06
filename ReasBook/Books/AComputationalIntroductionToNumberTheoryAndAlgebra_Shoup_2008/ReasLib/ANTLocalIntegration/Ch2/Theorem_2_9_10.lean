/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Algebra.Group.Even
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers

/-!
# Theorem 2.9.10: Euler's criterion in the unit group `Z*_{p^e}`

Source (Shoup, Theorem 2.27, §2.8.2 "Quadratic residues modulo `p^e`"): let `p` be an odd prime,
let `e` be a positive integer, and let `α ∈ Z*_{p^e}`. Then

(i) `α ^ (φ (p^e) / 2) = ± 1`;
(ii) if `α ∈ (Z*_{p^e})²` then `α ^ (φ (p^e) / 2) = 1`;
(iii) if `α ∉ (Z*_{p^e})²` then `α ^ (φ (p^e) / 2) = - 1`.

This is the prime-power analogue of Euler's criterion; the three clauses are independent atomic
claims.

Translation dictionary used below: the residue ring `Z_{p^e}` is `ZMod (p ^ e)` and its unit group
`Z*_{p^e}` is `(ZMod (p ^ e))ˣ`; `φ (p^e)` is `(p ^ e).totient`; and the source's membership
`α ∈ (Z*_{p^e})²` is the predicate `IsSquare α` on the unit group, i.e. `α` is a square in
`(ZMod (p ^ e))ˣ` (the project owner of `(Z*_n)^m` is `ZMod.Units.mthPowers`, bridged below at
`m = 2`). Primality is carried as the canonical instance `[Fact p.Prime]`; the oddness `Odd p` and
the positivity `0 < e` are explicit source hypotheses rather than typeclass data.

The prime case of this mathematics is owned by mathlib as `ZMod.euler_criterion_units` (the square
`↔` power-one form) and `ZMod.pow_div_two_eq_neg_one_or_one` (the `±1` dichotomy). Neither is
available for the unit group `(ZMod (p ^ e))ˣ` of a prime power, so the three source clauses are
stated here through the unit-group order `(p ^ e).totient` provided by `ZMod.card_units_eq_totient`
together with `Nat.totient_prime_pow`.
-/

public section

namespace ZMod

/-- Theorem 2.9.10 (1): let `p` be an odd prime and `e` a positive integer. Every unit
`α ∈ (ZMod (p ^ e))ˣ` satisfies `α ^ (φ (p ^ e) / 2) = 1 ∨ α ^ (φ (p ^ e) / 2) = -1`, the source's
dichotomy `α ^ (φ (p^e) / 2) = ± 1`. -/
theorem pow_totient_div_two_eq_one_or_neg_one (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e)
    (α : (ZMod (p ^ e))ˣ) :
    α ^ ((p ^ e).totient / 2) = 1 ∨ α ^ ((p ^ e).totient / 2) = -1 :=
  sorry

/-- Theorem 2.9.10 (2): let `p` be an odd prime and `e` a positive integer. If the unit
`α ∈ (ZMod (p ^ e))ˣ` is a square, then `α ^ (φ (p ^ e) / 2) = 1`. This is the source's
Euler criterion for prime-power units, the prime-power counterpart of
`ZMod.euler_criterion_units`. -/
theorem pow_totient_div_two_eq_one_of_isSquare (p e : ℕ) [Fact p.Prime] (hpodd : Odd p) (he : 0 < e)
    {α : (ZMod (p ^ e))ˣ} (hα : IsSquare α) :
    α ^ ((p ^ e).totient / 2) = 1 :=
  sorry

/-- Theorem 2.9.10 (3): let `p` be an odd prime and `e` a positive integer. If the unit
`α ∈ (ZMod (p ^ e))ˣ` is not a square, then `α ^ (φ (p ^ e) / 2) = -1`. This is the source's
definite non-square branch, complementing clause (2). -/
theorem pow_totient_div_two_eq_neg_one_of_not_isSquare (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) {α : (ZMod (p ^ e))ˣ} (hα : ¬ IsSquare α) :
    α ^ ((p ^ e).totient / 2) = -1 :=
  sorry

/-- Companion biconditional reuniting clauses (2) and (3): for an odd prime `p` and positive `e`, a
unit `α ∈ (ZMod (p ^ e))ˣ` is a square in `(ZMod (p ^ e))ˣ` if and only if
`α ^ (φ (p ^ e) / 2) = 1`. This is the reusable, library-facing form of the prime-power Euler
criterion. -/
theorem isSquare_iff_pow_totient_div_two_eq_one (p e : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (he : 0 < e) (α : (ZMod (p ^ e))ˣ) :
    IsSquare α ↔ α ^ ((p ^ e).totient / 2) = 1 :=
  sorry

/-- Bridge recovering the source's `α ∈ (Z*_n)²` phrasing: for any modulus `n`, a unit
`α ∈ (ZMod n)ˣ` lies in the subset of squares `(Z*_n)²` — the project owner
`ZMod.Units.mthPowers n 2` — exactly when `α` is a square unit. -/
theorem mem_mthPowers_two_iff_isSquare (n : ℕ) {α : (ZMod n)ˣ} :
    α ∈ ZMod.Units.mthPowers n 2 ↔ IsSquare α :=
  sorry

end ZMod

end

-- Canonical anchors for this item (prime case and the unit-group order/exponent facts):
-- pure reuse, not new declarations.
#check @ZMod.euler_criterion_units
#check @ZMod.pow_div_two_eq_neg_one_or_one
#check @ZMod.card_units_eq_totient
#check @Nat.totient_prime_pow
