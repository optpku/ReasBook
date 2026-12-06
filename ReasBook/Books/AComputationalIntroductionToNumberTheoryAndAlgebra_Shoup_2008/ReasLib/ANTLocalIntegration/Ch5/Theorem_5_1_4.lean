/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-- **Theorem 5.1.4** (Shoup, Theorem 5.6). The Chebyshev theta function
`ϑ x = ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p`, i.e. `Chebyshev.theta x`,
satisfies `ϑ x < 2 * (Real.log 2) * x` for every real number `x ≥ 1`. -/
theorem Chebyshev.theta_lt_two_log_two_mul (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.theta x < 2 * Real.log 2 * x := by
      have h0 : 0 ≤ x := le_trans (by norm_num) hx
      have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
      have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      rw [Chebyshev.theta_eq_log_primorial]
      have hp : (0 : ℝ) < primorial ⌊x⌋₊ := by
        exact_mod_cast primorial_pos _
      have hpb : (primorial ⌊x⌋₊ : ℝ) < (4 : ℝ)^⌊x⌋₊ := by
        exact_mod_cast primorial_lt_four_pow _ (by omega)
      have hlt := Real.log_lt_log hp hpb
      rw [Real.log_pow, hlog, mul_comm] at hlt
      exact hlt.trans_le (mul_le_mul_of_nonneg_left (Nat.floor_le h0) (by positivity))
