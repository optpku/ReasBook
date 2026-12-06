/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Quadratic-residue criteria modulo `12` for the prime `3`

Reusable core of Shoup, Example 12.1.2 (§12.1 "The Legendre symbol"): the criterion
`(3 | p) = 1 ↔ p % 12 = 1 ∨ p % 12 = 11` for an odd prime `p`, together with its square-residue
reading `IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 ∨ p = 3 ∨ p = 2`. For an odd prime `p ≠ 3`,
`3` is nonzero modulo `p`, so this is exactly `p ≡ ±1 (mod 12)`; the boundary case `p = 3` is
included in the square reading because `0` is a square modulo `3`.
-/

public section

namespace legendreSym

/-- Example 12.1.2 (1): quadratic-reciprocity criterion for the Legendre symbol `(3 | p)`:
for an odd prime `p`, `legendreSym p (3 : ℤ) = 1` if and only if `p % 12 = 1` or
`p % 12 = 11`, i.e. `p ≡ ±1 (mod 12)`.
The residue `3` is `0` modulo `p = 3`, so the hypothesis `p ≠ 2` is stated for oddness and `p = 3`
is excluded by the conclusion `legendreSym 3 3 = 0`. -/
theorem mod_twelve_three_eq_one_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (3 : ℤ) = 1 ↔ p % 12 = 1 ∨ p % 12 = 11 :=
  sorry

/-- Square-residue reading of the criterion for `3`: `3 : ZMod p` is a square if and only if
`p % 12 = 1`, `p % 12 = 11`, `p = 3`, or `p = 2`. The two small primes give the
squares 0 and 1 respectively. -/
theorem mod_twelve_three_isSquare_iff {p : ℕ} [Fact p.Prime] :
    IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 ∨ p = 3 ∨ p = 2 :=
  sorry

/-- Chinese-remainder presentation of the criterion: `n % 12` lies in the two classes `1` and `11`
exactly when `n` is `1` modulo both `4` and `3`, or `-1` modulo both `4` and `3`. Since `n % 3 = 2`
means `n ≡ -1 (mod 3)` and `n % 4 = 3` means `n ≡ -1 (mod 4)`, this is the source's displayed
case split. -/
theorem mod_twelve_three_crt_iff (n : ℕ) :
    (n % 12 = 1 ∨ n % 12 = 11) ↔
      (n % 4 = 1 ∧ n % 3 = 1) ∨ (n % 4 = 3 ∧ n % 3 = 2) :=
  sorry

/-- The coprimality condition in the `mod_twelve_three_crt_iff` presentation follows from the
conclusion: a prime `p` with `p % 12 = 1` or `p % 12 = 11` is coprime to `6`, hence `p ≠ 2` and
`p ≠ 3`. This records why the source's `p ≡ ±1 (mod 12)` answer automatically describes odd
primes distinct from its base prime. -/
theorem mod_twelve_coprime_six {p : ℕ} (hp : p.Prime)
    (h : p % 12 = 1 ∨ p % 12 = 11) : p.Coprime 6 :=
  sorry

/-- For q ≡ 3 modulo 4, reciprocity switches the square criterion when p ≡ 3 modulo 4. -/
theorem mod_four_mul_prime_eq_one_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq : q % 4 = 3) (hpq : p ≠ q) :
    legendreSym p (q : ℤ) = 1 ↔
      (p % 4 = 1 ∧ IsSquare (p : ZMod q)) ∨
      (p % 4 = 3 ∧ ¬ IsSquare (p : ZMod q)) := by sorry

/-- Boundary case of the mod-`4q` criterion: the base prime `q` is `0` modulo itself, so its
Legendre symbol is `legendreSym q (q : ℤ) = 0` rather than `1`. This explains why the
generalization `mod_four_mul_prime_eq_one_iff` must exclude `p = q` (the hypothesis `p ≠ q`);
without it the residue-class conclusion modulo `4q` would be applied at the degenerate point
where the symbol vanishes. -/
theorem prime_mod_four_three_eq_zero (q : ℕ) [Fact q.Prime] :
    legendreSym q (q : ℤ) = 0 :=
  sorry

end legendreSym

end
