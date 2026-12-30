/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallSpaceMargin

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Rational upper estimate for a positive square root. -/
def ceilingRoot (q : ℚ) : ℚ :=
  ((Nat.sqrt (q.num.toNat * q.den) + 1 : ℕ) : ℚ) / q.den

theorem approx (q : ℚ) (hq : 0 < q) :
    Real.sqrt (q : ℝ) ≤ (ceilingRoot q : ℝ) ∧
    (ceilingRoot q : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
  let k := q.num.toNat * q.den
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hk : 0 < k := Nat.mul_pos (by omega) q.den_pos
  have he : (k : ℝ) = (q : ℝ) * q.den ^ 2 := by
    have e : (q.num : ℝ) / q.den = (q : ℝ) := by exact_mod_cast Rat.num_div_den q
    unfold k
    rw [Nat.cast_mul,show (q.num.toNat : ℝ) = (q.num : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn.le]
    rw [← e]
    field_simp
  let u := Real.sqrt (q : ℝ) * q.den
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ^ 2 = (k : ℝ) := by
    rw [he]
    unfold u
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hlo : (k.sqrt : ℝ) ^ 2 ≤ (k : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le k
  have hhi : (k : ℝ) < ((k.sqrt : ℝ) + 1)^2 := by
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt k
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hu1 : 1 ≤ u := by nlinarith
  have hu2 : (k.sqrt : ℝ) ≤ u := by nlinarith
  have hu3 : u ≤ (k.sqrt : ℝ) + 1 := by nlinarith
  have eq : (ceilingRoot q : ℝ) = ((k.sqrt : ℝ) + 1) / q.den := by
    simp [ceilingRoot,k]
  rw [eq,le_div_iff₀ hd,div_le_iff₀ hd,mul_assoc]
  exact ⟨hu3,show (k.sqrt : ℝ) + 1 ≤ 2 * u by linarith⟩

end FlatnessBits.Central
