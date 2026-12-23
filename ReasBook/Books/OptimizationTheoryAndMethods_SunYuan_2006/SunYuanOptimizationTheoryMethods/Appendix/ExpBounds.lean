/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.Data
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rational certificates for the exponential in the benchmark data

Range reduction followed by the order-12 Taylor bound in mathlib. All
rounding (including the return to the original range) is kernel-checked.
-/

noncomputable section

namespace SunYuan.TestFunctions

namespace ExpBounds

open Real

def taylor (z : ℝ) : ℝ :=
  1 + z * (1 + z/2 * (1 + z/3 * (1 + z/4 * (1 + z/5 * (1 + z/6 * (1 + z/7 * (1 + z/8 * (1 + z/9 * (1 + z/10 * (1 + z/11))))))))))

theorem near {z : ℝ} (h : |z| ≤ 0.16) :
    |exp z - taylor z| ≤ 0.000000000000000001 := by
  have he := exp_bound (show |z| ≤ 1 by linarith) (by decide : 0 < 12)
  have hi : (∑ m ∈ Finset.range 12, z ^ m / m.factorial) = taylor z := by
    norm_num [Finset.sum_range_succ,Nat.factorial,taylor]
    ring
  rw [hi] at he
  refine he.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 12)
    (by positivity)) ?_
  norm_num [Nat.factorial]

theorem bracket (x l u a b : ℝ) (hx : |x/64| ≤ 0.16) (ha : 0 ≤ a)
    (hl : a ≤ taylor (x/64) - 0.000000000000000001)
    (hu : taylor (x/64) + 0.000000000000000001 ≤ b)
    (hp : l ≤ a^64) (hq : b^64 ≤ u) : exp x ∈ Set.Icc l u := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (near hx)
  have he : exp x = exp (x/64)^64 := by
    rw [← exp_nat_mul]
    norm_num
    ring
  rw [he]
  exact ⟨hp.trans (pow_le_pow_left₀ ha (by linarith only [h₁,hl]) _),
    (pow_le_pow_left₀ (exp_pos _).le (by linarith only [h₂,hu]) _).trans hq⟩

end ExpBounds

end SunYuan.TestFunctions
