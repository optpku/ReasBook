/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedNormals

namespace FlatnessBits.UpdateSize
open scoped Matrix
open ReducedSize Central Rounded
open Projection (height_mul height_sub)

theorem to_height (x : ℚ) : height x ≤ EncodingSize.rational x := by
  rw [height,EncodingSize.rational_eq]
  omega

theorem to_length (x : ℚ) : EncodingSize.rational x ≤ 2 * height x + 1 := by
  rw [height,EncodingSize.rational_eq]
  omega

theorem div_height (x y : ℚ) : height (x / y) ≤ 2 * (height x + height y) + 1 := by
  have := Endpoints.rational_div x y
  have hx := to_length x
  have hy := to_length y
  have hd := to_height (x / y)
  omega

theorem cast_height (n : ℕ) : height (n : ℚ) ≤ n.size + 1 := by
  rw [height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,Nat.size_one]
  omega

theorem root_height (x : ℚ) : height (ceilingRoot x) ≤ 6 * height x + 7 := by
  let a := x.num.toNat * x.den
  have ha : a.size ≤ 2 * height x := by
    have h : x.num.toNat ≤ x.num.natAbs := by omega
    have hn := Nat.size_le_size h
    have hm : a.size ≤ x.num.toNat.size + x.den.size := by
      rw [Nat.size_le,pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
    unfold height
    omega
  have hs : (a.sqrt + 1).size ≤ a.size + 1 := by
    rw [Nat.size_le,pow_succ]
    have h := Nat.lt_size_self a
    have := Nat.sqrt_le_self a
    omega
  change height (((a.sqrt + 1 : ℕ) : ℚ) / x.den) ≤ _
  apply (div_height _ _).trans
  have h₁ := cast_height (a.sqrt + 1)
  have h₂ := cast_height x.den
  have h₃ : x.den.size ≤ height x := le_max_right _ _
  omega

theorem rate_height (k : ℕ) : height (rate k) ≤ 2 * k + 23 := by
  unfold rate
  apply (div_height _ _).trans
  have ha := height_mul 64 ((k : ℚ) + 1)
  have hb := height_add (k : ℚ) 1
  have hc := cast_height k
  have hs : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have h₁ : height 1 = 1 := by decide
  have h₂ : height 64 = 7 := by decide
  omega

end FlatnessBits.UpdateSize
