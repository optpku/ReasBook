/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_10_12_SumTwoSquares
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Remark_2_10_2

/-!
# Exercise 2.10.12 (Shoup, Exercise 2.44): primes dividing a sum of two squares

Let `n` be positive, `p` be an odd prime dividing `n`, and `n ∣ r²+t²`.

(a) If `p` divides neither coordinate, then `p ≡ 1 (mod 4)`.
(b) If `p` divides one coordinate, it divides both and `p² ∣ r²+t²`.
    The reduced sum is zero modulo `n / gcd(n, p²)`.

The printed assertion `p² ∣ n` fails when `n = p = r = t = 3`.
When `p² ∣ n` is given separately, the reduced modulus is the printed `n / p²`.
The item-owned `Ch2.Exercise_2_10_12_SumTwoSquares` carries the divisibility identities.
-/

public section

namespace Int

/-- Exercise 2.10.12 (1) (Shoup, Exercise 2.44): if `p` divides neither `r` nor `t`, then
`p ≡ 1 (mod 4)`, in the explicit residue form `p % 4 = 1`. -/
theorem prime_dvd_sq_add_sq_modFourEqOne {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n) (hpodd : Odd p)
    (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n) (hr : ¬ (p : ℤ) ∣ r)
    (ht : ¬ (p : ℤ) ∣ t) : p % 4 = 1 :=
  sorry

/-- Exercise 2.10.12 (2) (Shoup, Exercise 2.44): clause (b), first direction. If `p` divides
`r` and has odd prime order dividing `n` with `n ∣ r ^ 2 + t ^ 2`, then `p` divides `t` as well. -/
theorem prime_dvd_right_of_dvd_sq_add_sq {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n) (hpodd : Odd p)
    (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n) (hr : (p : ℤ) ∣ r) :
    (p : ℤ) ∣ t :=
  sorry

/-- Exercise 2.10.12 (3) (Shoup, Exercise 2.44): clause (b), mirror direction. If `p` divides
`t` and has odd prime order dividing `n` with `n ∣ r ^ 2 + t ^ 2`, then `p` divides `r` as well. -/
theorem prime_dvd_left_of_dvd_sq_add_sq {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n) (hpodd : Odd p)
    (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n) (ht : (p : ℤ) ∣ t) :
    (p : ℤ) ∣ r :=
  sorry

/-- The automatic conclusion is divisibility of r²+t² by p².
Divisibility of n itself fails, for example n=p=3 and r=t=3. -/
theorem prime_sq_dvd_of_dvd_sq_add_sq {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n) (hpodd : Odd p)
    (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n)
    (h : (p : ℤ) ∣ r ∨ (p : ℤ) ∣ t) :
    (p : ℤ)^2 ∣ r^2 + t^2 :=
  sorry

/-- In general cancel exactly the common factor gcd(n,p²). When p² divides n,
this specializes to the book's modulus n/p². -/
theorem sq_add_sq_div_p_congruence_mod_gcd {p n : ℕ} [Fact p.Prime]
    (hnpos : 0 < n) (hpodd : Odd p) (r t : ℤ) (hn : (n : ℤ) ∣ r^2 + t^2)
    (hpn : p ∣ n) (h : (p : ℤ) ∣ r ∨ (p : ℤ) ∣ t) :
    (r / (p : ℤ))^2 + (t / (p : ℤ))^2 ≡ 0
      [ZMOD ((n / Nat.gcd n (p^2) : ℕ) : ℤ)] :=
  sorry

/-- Exercise 2.10.12 (5) (Shoup, Exercise 2.44): clause (b), third claim. If `p` divides one of
`r`, `t`, then `(r / p) ^ 2 + (t / p) ^ 2 ≡ 0 (mod n / p ^ 2)`. With
`hred : (n / p ^ 2) * p ^ 2 = n` making `n / p ^ 2` the exact complementary factor, this is the
source's reduced congruence, stated with `Int.ModEq` over the explicit quotients `r / p`, `t / p`. -/
theorem sq_add_sq_div_p_congruence_of_dvd {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n) (hpodd : Odd p)
    (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n)
    (h : (p : ℤ) ∣ r ∨ (p : ℤ) ∣ t)
    (hred : (n / p ^ 2 : ℤ) * (p : ℤ) ^ 2 = (n : ℤ)) :
    (r / (p : ℤ)) ^ 2 + (t / (p : ℤ)) ^ 2 ≡ 0 [ZMOD (n / p ^ 2 : ℤ)] :=
  sorry

/-- Exercise 2.10.12 (6) (Shoup, Exercise 2.44): congruence phrasing of clause (a): if `p` divides
neither `r` nor `t`, then `p ≡ 1 (mod 4)`, phrased as the congruence `p ≡ 1 [ZMOD 4]`.
This is the source-literal congruence reading of clause (a),
matching `Int.prime_dvd_sq_add_sq_modFourEqOne`. -/
theorem prime_dvd_sq_add_sq_modEq_one {p n : ℕ} [Fact p.Prime] (hnpos : 0 < n) (hpodd : Odd p)
    (r t : ℤ) (hn : (n : ℤ) ∣ r ^ 2 + t ^ 2) (hpn : p ∣ n) (hr : ¬ (p : ℤ) ∣ r)
    (ht : ¬ (p : ℤ) ∣ t) : p ≡ 1 [ZMOD 4] :=
  sorry

end Int

end

-- Canonical reuse checks: the residue and `p ≡ 1 (mod 4)` owners behind clause (a).
#check ZMod.mod_four_ne_three_of_sq_eq_neg_sq'
#check ZMod.exists_sq_eq_neg_one_iff
#check ZMod.modFourEqOne_iff_modFourNeThree
#check Nat.sq_add_sq_modEq
