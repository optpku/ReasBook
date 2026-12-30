/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.TagBuild.Arithmetic

namespace CuttingStockProblem.Cells820.TagBuild
open BitRun

def minW (x y : Word) : Work Word := do return if ← leW x y then x else y
def maxW (x y : Word) : Work Word := do return if ← leW x y then y else x

@[simp] lemma min_out (x y : ℕ) : (minW (enc x) (enc y)).out = enc (min x y) := by
  simp only [minW,bind_out,pure_out,le_out,decide_eq_true_eq,min_def]; split <;> rfl

@[simp] lemma max_out (x y : ℕ) : (maxW (enc x) (enc y)).out = enc (max x y) := by
  simp only [maxW,bind_out,pure_out,le_out,decide_eq_true_eq,max_def]; split <;> rfl

lemma min_steps (x y w : ℕ) (hy : y < 2^w) : (minW (enc x) (enc y)).steps ≤ 2*w+5 := by
  simp only [minW,bind_steps,pure_steps]; have := le_steps x y w hy; omega

lemma max_steps (x y w : ℕ) (hy : y < 2^w) : (maxW (enc x) (enc y)).steps ≤ 2*w+5 := by
  simp only [maxW,bind_steps,pure_steps]; have := le_steps x y w hy; omega

def numeral : ℕ → Work Word
  | 0 => pure []
  | n+1 => do plusW (← numeral n) (enc 1)

@[simp] lemma numeral_out (n : ℕ) : (numeral n).out = enc n := by
  induction n with
  | zero => exact ((Control.word_nil 0).mpr rfl).symm
  | succ n ih => simp only [numeral,bind_out,ih,plus_out]

lemma numeral_steps (n : ℕ) : (numeral n).steps ≤ 1+n*(n+3) := by
  induction n with
  | zero => simp [numeral]
  | succ n ih =>
    have h := (plus_spec n 1 (n+1) (by exact lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
      (by exact lt_of_le_of_lt (Nat.succ_pos _) Nat.lt_two_pow_self)).2
    simp only [numeral,bind_steps,numeral_out]
    nlinarith

def shiftW (x : Word) : ℕ → Work Word
  | 0 => pure x
  | n+1 => do return Control.write 0 (← shiftW x n)

@[simp] lemma shift_out (x n : ℕ) : (shiftW (enc x) n).out = enc (x*2^n) := by
  induction n with
  | zero => simp [shiftW]
  | succ n ih =>
    simp only [shiftW,bind_out,pure_out,ih,enc,Control.write_word _ 0 (by decide)]
    congr 1; ring

@[simp] lemma shift_steps (x : Word) (n : ℕ) : (shiftW x n).steps = 2*n+1 := by
  induction n <;> simp_all [shiftW]; omega

abbrev Ends := Word × Word

/-- j < 2d is enforced by the bounded tag type. Still test the lower
condition d ≤ j and the right distance before admitting the interval. -/
def endpoints (W : Word) (d k j l r : ℕ) : Work Ends := do
  let D ← numeral d
  let J ← numeral j
  let ok ← leW D J
  let z ← minusW (← shiftW J k) D
  let h ← plusW z (← minusW (← shiftW (enc 1) k) (enc 1))
  let h₁ ← plusW h (enc 1)
  let R ← shiftW (enc 1) r
  let right ← leW R h₁
  let v ← plusW W (enc 1)
  let a ← minusW (← plusW z (← shiftW (enc 1) l)) (enc 1)
  let b ← minusW (← plusW h (enc 2)) (← shiftW (enc 1) (r+1))
  let low ← minW v (← maxW a b)
  let t ← minusW (← plusW z (← shiftW (enc 1) (l+1))) (enc 2)
  let u ← minusW h₁ R
  let high ← minW W (← minW t u)
  return (if ok && right then low else v,high)

theorem endpoints_out (W d k j l r : ℕ) (hj : j < 2*d) :
    (endpoints (enc W) d k j l r).out =
      (enc (Windows.lower d W ((k,j),l,r)),enc (Windows.upper d W ((k,j),l,r))) := by
  simp only [endpoints,bind_out,pure_out,numeral_out,shift_out,one_mul,le_out,plus_out,
    minus_out,min_out,max_out,Bool.and_eq_true,decide_eq_true_eq,
    Windows.lower,Windows.upper,hi,lo,span,hj,true_and]
  split <;> rfl

def width (d L : ℕ) := L+(2*d+8)
def fee (d L : ℕ) := 2*(1+2*d*(2*d+3)) + 70*(width d L+5)

set_option maxHeartbeats 1000000 in
theorem endpoints_steps (W d k j l r L : ℕ) (hW : W < 2^L) (hj : j < 2*d)
    (hk : k ≤ L) (hl : l ≤ L) (hr : r ≤ L) :
    (endpoints (enc W) d k j l r).steps ≤ fee d L := by
  let w := width d L
  have hB : 2*d*2^L + 8*2^L < 2^w := by
    rw [← Nat.add_mul,Nat.mul_comm,show w = L+(2*d+8) from rfl,pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
  have hp := Nat.two_pow_pos L
  have hd : 2*d ≤ 2*d*2^L := Nat.le_mul_of_pos_right _ hp
  have hk' := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hl' := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have hr' := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hj' := Nat.mul_le_mul hj.le hk'
  let z := j*2^k-d
  let h := z+(2^k-1)
  have hz : z ≤ 2*d*2^L := by unfold z; omega
  have hh : h ≤ 2*d*2^L + 2^L := by unfold h; omega
  have hn := numeral_steps d
  have hn' := numeral_steps j
  have hd' := Nat.mul_le_mul (show d ≤ 2*d by omega) (show d+3 ≤ 2*d+3 by omega)
  have hj₂ := Nat.mul_le_mul hj.le (show j+3 ≤ 2*d+3 by omega)
  have a₁ := le_steps d j w (by omega)
  have a₂ := minus_steps (j*2^k) d w (by omega)
  have a₃ := minus_steps (2^k) 1 w (by omega)
  have a₄ := (plus_spec z (2^k-1) w (by omega) (by omega)).2
  have a₅ := (plus_spec h 1 w (by omega) (by omega)).2
  have a₆ := le_steps (2^r) (h+1) w (by omega)
  have a₇ := (plus_spec W 1 w (by omega) (by omega)).2
  have a₈ := (plus_spec z (2^l) w (by omega) (by omega)).2
  have a₉ := minus_steps (z+2^l) 1 w (by omega)
  have b₁ := (plus_spec h 2 w (by omega) (by omega)).2
  have b₂ := minus_steps (h+2) (2^(r+1)) w (by omega)
  have h₂ : h+2-2^(r+1) < 2^w := lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have h₁ : h+1-2^r < 2^w := lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have b₃ := max_steps (z+2^l-1) (h+2-2^(r+1)) w h₂
  have b₄ := min_steps (W+1) (max (z+2^l-1) (h+2-2^(r+1))) w (max_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) h₂)
  have b₅ := (plus_spec z (2^(l+1)) w (by omega) (by rw [pow_succ]; omega)).2
  have b₆ := minus_steps (z+2^(l+1)) 2 w (by rw [pow_succ]; omega)
  have b₇ := minus_steps (h+1) (2^r) w (by omega)
  have b₈ := min_steps (z+2^(l+1)-2) (h+1-2^r) w h₁
  have b₉ := min_steps W (min (z+2^(l+1)-2) (h+1-2^r)) w (lt_of_le_of_lt (min_le_right _ _) h₁)
  have hw : L ≤ w := Nat.le_add_right _ _
  simp only [endpoints,bind_steps,pure_steps,numeral_out,shift_steps,shift_out,
    one_mul,plus_out,minus_out,max_out,min_out,fee]
  simp only [h,z] at a₄ a₅ a₆ a₈ a₉ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉
  omega

end CuttingStockProblem.Cells820.TagBuild
