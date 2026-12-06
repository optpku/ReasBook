/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Theorem 12.1.1 (Shoup, §12.1 "The Legendre symbol")

For an odd prime `p` and integers `a, b`, the Legendre symbol `(a | p)`, represented here by
mathlib's integer-valued `legendreSym p a`, satisfies the five source clauses: the Euler-criterion
congruence, the value at `-1`, multiplicativity, congruence invariance, the value at `2`, and the
signed quadratic reciprocity law for a second odd prime `q`.

Translation dictionary: `(a | p)` is `legendreSym p a`; "`≡ (mod p)`" is equality in `ZMod p`
for the power congruence (i) and `Int.ModEq a b p` for the symbol equality (iii); oddness of `p`
is the explicit hypothesis `p ≠ 2` alongside `[Fact p.Prime]`. The exponent `(p - 1) / 2` of the
source is kept verbatim in the declarations below; it agrees with mathlib's canonical `p / 2`
only under the oddness hypothesis `p ≠ 2`. Clause (iv)'s exponent `(p ^ 2 - 1) / 8` is natural
number division, which agrees with the source's rational exponent because `8 ∣ p ^ 2 - 1` for
odd `p`.
-/

public section

/-
Theorem 12.1.1 (canonical owners): the Legendre-symbol facts underlying the five source
clauses are mathlib's `legendreSym.eq_pow` (Euler criterion, clause (i)), `legendreSym.at_neg_one`
and `ZMod.χ₄_eq_neg_one_pow` (value at `-1`), `legendreSym.mul` (multiplicativity, clause (ii)),
`legendreSym.mod` and `ZMod.intCast_eq_intCast_iff` (congruence invariance, clause (iii)),
`legendreSym.at_two` and `ZMod.χ₈_nat_eq_if_mod_eight` (value at `2`, clause (iv)), and
`legendreSym.quadratic_reciprocity'` (signed reciprocity, clause (v)).
-/
#check legendreSym.eq_pow
#check legendreSym.at_neg_one
#check ZMod.χ₄_eq_neg_one_pow
#check legendreSym.mul
#check legendreSym.mod
#check ZMod.intCast_eq_intCast_iff
#check legendreSym.at_two
#check ZMod.χ₈_nat_eq_if_mod_eight
#check legendreSym.quadratic_reciprocity'

namespace legendreSym

/-- Theorem 12.1.1 (1): for an odd prime `p` and an integer `a`, the Legendre symbol `(a | p)` is
congruent modulo `p` to `a ^ ((p - 1) / 2)`; stated as equality in `ZMod p` with the source
exponent `(p - 1) / 2`. -/
theorem pow_eq_pow_div_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by
  have hodd := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two Fact.out hp2)
  have h : (p - 1) / 2 = p / 2 := by omega
  rw [h]
  exact eq_pow p a

/-- Theorem 12.1.1 (1), in particular: for an odd prime `p`, `(-1 | p)` equals
`(-1) ^ ((p - 1) / 2)`. -/
theorem at_neg_one_eq_neg_one_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  have hodd := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two Fact.out hp2)
  have h : (p - 1) / 2 = p / 2 := by omega
  rw [at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow hodd, h]

/-- Theorem 12.1.1 (2): the Legendre symbol is multiplicative in its first argument:
`(a | p) (b | p) = (a * b | p)` for every odd prime `p` and integers `a`, `b`. -/
theorem mul_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b : ℤ) :
    legendreSym p a * legendreSym p b = legendreSym p (a * b) := by
  exact (legendreSym.mul p a b).symm

/-- Theorem 12.1.1 (3): if `a ≡ b (mod p)`, then `(a | p) = (b | p)` for every prime `p`. -/
theorem eq_of_modEq {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ)]) :
    legendreSym p a = legendreSym p b := by
  rw [legendreSym.mod p a, legendreSym.mod p b, h.eq]

/-- Theorem 12.1.1 (4): for an odd prime `p`, `(2 | p)` equals `(-1) ^ ((p ^ 2 - 1) / 8)`. -/
theorem at_two_eq_neg_one_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hodd := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two Fact.out hp2)
  let k := p / 8
  let r := p % 8
  have hp : p = 8 * k + r := by dsimp [k, r]; omega
  have hs : p ^ 2 = 16 * (k * (4 * k + r)) + r ^ 2 := by
    calc
      p ^ 2 = (8 * k + r) ^ 2 := congrArg (· ^ 2) hp
      _ = _ := by ring
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    dsimp [r]
    omega
  rw [at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ p % 2 = 0)]
  change (if r = 1 ∨ r = 7 then (1 : ℤ) else -1) = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8)
  rcases hr with hr | hr | hr | hr
  · have h : (p ^ 2 - 1) / 8 = 2 * (k * (4 * k + r)) + 0 := by
      rw [hr] at hs ⊢
      norm_num at hs
      omega
    rw [h, pow_add, pow_mul]
    norm_num [hr]
  · have h : (p ^ 2 - 1) / 8 = 2 * (k * (4 * k + r)) + 1 := by
      rw [hr] at hs ⊢
      norm_num at hs
      omega
    rw [h, pow_add, pow_mul]
    norm_num [hr]
  · have h : (p ^ 2 - 1) / 8 = 2 * (k * (4 * k + r)) + 3 := by
      rw [hr] at hs ⊢
      norm_num at hs
      omega
    rw [h, pow_add, pow_mul]
    norm_num [hr]
  · have h : (p ^ 2 - 1) / 8 = 2 * (k * (4 * k + r)) + 6 := by
      rw [hr] at hs ⊢
      norm_num at hs
      omega
    rw [h, pow_add, pow_mul]
    norm_num [hr]

/-- Theorem 12.1.1 (5): quadratic reciprocity in signed form: if `p` and `q` are odd primes, then
`(p | q) = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) (q | p)`. -/
theorem quadratic_reciprocity_signed {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    legendreSym q p = (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) * legendreSym p q := by
  have hpOdd := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two Fact.out hp2)
  have hqOdd := Nat.odd_iff.mp (Nat.Prime.odd_of_ne_two Fact.out hq2)
  have hp : (p - 1) / 2 = p / 2 := by omega
  have hq : (q - 1) / 2 = q / 2 := by omega
  rw [hp, hq]
  exact quadratic_reciprocity' hp2 hq2

end legendreSym

end
