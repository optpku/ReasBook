/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.NatAbs
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Exercise 2.10.12 (Shoup, Exercise 2.44): an odd prime dividing a sum of two squares

Reusable integer-divisibility core behind the source exercise. Let `n` be a positive integer,
`p` an odd prime dividing `n`, and `r, t ∈ ℤ` with `n ∣ r ^ 2 + t ^ 2`.

* If `p` divides one of `r`, `t` then it divides the other (`Int.dvd_right_of_prime_dvd_sq_add_sq`
  and its mirror `Int.dvd_left_of_prime_dvd_sq_add_sq`), so `p ^ 2 ∣ r ^ 2 + t ^ 2`.
* Dividing the sum by `p ^ 2` gives the integer identity `r ^ 2 + t ^ 2 = p ^ 2 *
  ((r / p) ^ 2 + (t / p) ^ 2)` (`Int.sq_add_sq_eq_div_p_add`), which reduces the congruence
  modulo `n / p ^ 2` when `p ^ 2 ∣ n` is given separately.
* If `p` divides neither `r` nor `t`, then `p % 4 ≠ 3`
  (`Int.mod_four_ne_three_of_prime_dvd_sq_add_sq`), the canonical residue form underlying
  `p ≡ 1 (mod 4)`.

The statements are stated over `ℤ` with the congruence carried by `Int.ModEq`'s
`≡ · [ZMOD ·]` notation and the divisible-by-`p` conclusions in the integer-divisibility form
`(p : ℤ) ∣ ·`, matching the sibling items `Ch2/Theorem_2_10_3.lean` and
`Ch2/Remark_2_10_2.lean`.
The source's quotient formulas `r / p` and `n / p ^ 2` are exposed only under explicit
divisibility hypotheses, where the integer quotients are well defined.
-/

public section

namespace Int

/-- When p divides one term of a zero sum of squares modulo p, it divides the other. -/
theorem dvd_left_of_prime_dvd_sq_add_sq {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n)
    (hpodd : Odd p) (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n)
    (ht : (p : ℤ) ∣ t) : (p : ℤ) ∣ r :=
  sorry

theorem dvd_right_of_prime_dvd_sq_add_sq {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n)
    (hpodd : Odd p) (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n)
    (hr : (p : ℤ) ∣ r) : (p : ℤ) ∣ t :=
  sorry

/-- Divisibility of both coordinates forces p² to divide the sum of squares. -/
theorem sq_dvd_of_prime_sq_add_sq_dvd {p : ℕ} (r t : ℤ)
    (hr : (p : ℤ) ∣ r) (ht : (p : ℤ) ∣ t) :
    (p : ℤ)^2 ∣ r^2 + t^2 :=
  sorry

/-- Clause (b), factorization identity: with `p ∣ r` and `p ∣ t`, the sum of squares factors as
`r ^ 2 + t ^ 2 = p ^ 2 * ((r / p) ^ 2 + (t / p) ^ 2)`. This exposes the source's `r / p`, `t / p`
coordinates and is the bridge turning the original congruence into the congruence modulo `n / p ^ 2`
of `Int.sq_add_sq_div_p_congruence`. -/
theorem sq_add_sq_eq_div_p_add {p : ℕ} (r t : ℤ) (hr : (p : ℤ) ∣ r) (ht : (p : ℤ) ∣ t) :
    r ^ 2 + t ^ 2 = (p : ℤ) ^ 2 * ((r / (p : ℤ)) ^ 2 + (t / (p : ℤ)) ^ 2) :=
  sorry

/-- Clause (b), congruence reduction: for an odd prime `p ∣ n` with `n ∣ r ^ 2 + t ^ 2` and `p`
dividing both `r` and `t`, the reduced coordinates satisfy `(r / p) ^ 2 + (t / p) ^ 2 ≡ 0
(mod n / p ^ 2)`. With `hred : (n / p ^ 2) * p ^ 2 = n` making `n / p ^ 2` the exact complementary
factor, this is the source's `(r / p) ^ 2 + (t / p) ^ 2 ≡ 0 (mod n / p ^ 2)` recovered through
`Int.sq_add_sq_eq_div_p_add`. -/
theorem sq_add_sq_div_p_congruence {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n) (r t : ℤ)
    (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n) (hr : (p : ℤ) ∣ r) (ht : (p : ℤ) ∣ t)
    (hred : (n / p ^ 2 : ℤ) * (p : ℤ) ^ 2 = (n : ℤ)) :
    (r / (p : ℤ)) ^ 2 + (t / (p : ℤ)) ^ 2 ≡ 0 [ZMOD (n / p ^ 2 : ℤ)] :=
  sorry

/-- Clause (a), canonical residue form: for an odd prime `p ∣ n` with `n ∣ r ^ 2 + t ^ 2` and
`p` dividing neither `r` nor `t`, we have `p % 4 ≠ 3`. Reducing modulo `p` gives a nonzero residue
`y = t` with `x ^ 2 = -y ^ 2`, which `ZMod.mod_four_ne_three_of_sq_eq_neg_sq'` turns into
`p % 4 ≠ 3`. -/
theorem mod_four_ne_three_of_prime_dvd_sq_add_sq {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n)
    (hpodd : Odd p) (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n)
    (hr : ¬ (p : ℤ) ∣ r) (ht : ¬ (p : ℤ) ∣ t) : p % 4 ≠ 3 :=
  sorry

end Int

end

/-! Canonical owners and tools cited by the source, recorded for reuse:

* `ZMod.mod_four_ne_three_of_sq_eq_neg_sq'` — `x ^ 2 = -y ^ 2` with `y ≠ 0` in `ZMod p` forces
  `p % 4 ≠ 3`; the residue-ring tool behind clause (a).
* `ZMod.exists_sq_eq_neg_one_iff` — `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`.
* `ZMod.modFourEqOne_iff_modFourNeThree` — for an odd prime, `p % 4 = 1 ↔ p % 4 ≠ 3`
  (`Ch2/Remark_2_10_2.lean`), the source's `p ≡ 1 (mod 4)` reading.
* `Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one` — the `n`-level residue form.
* `Int.ModEq` — the congruence carrier `≡ · [ZMOD ·]` used above. -/

#check ZMod.mod_four_ne_three_of_sq_eq_neg_sq'
#check ZMod.exists_sq_eq_neg_one_iff
#check Int.ModEq
