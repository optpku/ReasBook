/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Example_2_3_4_LinearCongruence

/-!
# Theorem 2.3.1: solving the linear congruence `a * z ≡ b [ZMOD n]`

The source theorem states: let `a : ℤ` and `n : ℤ` with `n > 0`, and let `d := gcd(a, n)`.
Then (1) for every `b : ℤ`, the congruence `a * z ≡ b [ZMOD n]` has a solution `z : ℤ` if and
only if `d ∣ b`; (2) for every `z : ℤ`, `a * z ≡ 0 [ZMOD n]` if and only if
`z ≡ 0 [ZMOD n / d]`; (3) for all `z z' : ℤ`, `a * z ≡ a * z' [ZMOD n]` if and only if
`z ≡ z' [ZMOD n / d]`.

The modulus is carried as `n : ℤ` with `0 < n`, matching the source and the mathlib cancellation
API, and the reduced modulus is the integer quotient `n / (Int.gcd a n : ℤ)`. The greatest common
divisor is the canonical `Int.gcd a n : ℕ` viewed in `ℤ`. The three atomic clauses (1), (2), (3)
are stated as separate theorems; clause (1) is the project anchor
`Int.ModEq.solvable_iff_gcd_dvd`.
-/

public section

namespace Int.ModEq

/-- Theorem 2.3.1 (1): for `a, b : ℤ` and `n : ℤ` with `n > 0`, the congruence
`a * z ≡ b [ZMOD n]` has a solution `z : ℤ` if and only if `(Int.gcd a n : ℤ) ∣ b`. -/
theorem linearCongruence_solvable_iff (a b : ℤ) {n : ℤ} (hn : 0 < n) :
    (∃ z : ℤ, a * z ≡ b [ZMOD n]) ↔ ((Int.gcd a n : ℤ) ∣ b) :=
  by
    constructor
    · rintro ⟨z, hz⟩
      have hd₁ : (Int.gcd a n : ℤ) ∣ a * z := dvd_mul_of_dvd_left (Int.gcd_dvd_left a n)
      have hd₂ : (Int.gcd a n : ℤ) ∣ b - a * z :=
        dvd_trans (Int.gcd_dvd_right a n) (Int.modEq_iff_dvd.mp hz)
      have he : a * z + (b - a * z) = b := by omega
      simpa only [he] using dvd_add hd₁ hd₂
    · rintro ⟨k, hk⟩
      refine ⟨Int.gcdA a n * k, Int.modEq_iff_dvd.mpr ⟨Int.gcdB a n * k, ?_⟩⟩
      rw [hk, Int.gcd_eq_gcd_ab]
      simp only [Int.add_mul, Int.mul_assoc]
      omega

/-- Theorem 2.3.1 (2): for `a, z : ℤ` and `n : ℤ` with `n > 0`, we have
`a * z ≡ 0 [ZMOD n]` if and only if `z ≡ 0 [ZMOD n / (Int.gcd a n : ℤ)]`, where
`d := Int.gcd a n` is viewed in `ℤ` and the reduced modulus is the integer quotient `n / d`. -/
theorem mul_modEq_zero_iff (a z : ℤ) {n : ℤ} (hn : 0 < n) :
    (a * z ≡ 0 [ZMOD n]) ↔ (z ≡ 0 [ZMOD n / (Int.gcd a n : ℤ)]) :=
  by
    have h₁ := (Int.gcd_comm n a)
    constructor
    · intro h
      have h' : a * z ≡ a * 0 [ZMOD n] := by simpa only [mul_zero] using h
      simpa only [h₁] using Int.ModEq.cancel_left_div_gcd hn h'
    · intro h
      have hd : ((Int.gcd a n : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left a n
      have hn' : ((Int.gcd a n : ℕ) : ℤ) ∣ n := Int.gcd_dvd_right a n
      obtain ⟨b, hb⟩ := hd
      rw [hb]
      have hh := h.mul_left' (c := ((Int.gcd a n : ℕ) : ℤ))
      rw [Int.mul_ediv_cancel' hn'] at hh
      simpa only [mul_left_comm, mul_assoc, mul_zero] using hh.mul_left b

/-- Theorem 2.3.1 (3): for `a, z, z' : ℤ` and `n : ℤ` with `n > 0`, we have
`a * z ≡ a * z' [ZMOD n]` if and only if `z ≡ z' [ZMOD n / (Int.gcd a n : ℤ)]`, where
`d := Int.gcd a n` is viewed in `ℤ` and the reduced modulus is the integer quotient `n / d`. -/
theorem mul_modEq_iff (a z z' : ℤ) {n : ℤ} (hn : 0 < n) :
    (a * z ≡ a * z' [ZMOD n]) ↔ (z ≡ z' [ZMOD n / (Int.gcd a n : ℤ)]) :=
  by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, ← mul_sub]
    simpa only [Int.modEq_iff_dvd, zero_sub, dvd_neg] using
      (mul_modEq_zero_iff a (z' - z) hn)

end Int.ModEq

end
