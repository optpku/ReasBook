/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DivisionDigit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMagnitude

/-! Binary long division. Recurse to the most significant digit, then
reconstruct the quotient and update the remainder one digit at a time.
All trial subtractions and decisions run on words. -/
namespace FlatnessBits.WordDivision
open Binary DivisionDigit FractionOps

def loop (negD : Bits) : Bits → Option (Bits × Bits × ℕ)
  | [] => do
    let (z,t) ← load negD.length 0
    return ([],z,t)
  | p :: xs => do
    let (qs,r,t) ← loop negD xs
    let (b,v,u) ← digit negD p r
    return (b :: qs,v,t+u)

theorem split_num (a d : ℕ) (hd : d ≠ 0) :
    let r := bring (a / 2 % d) (low (a : ℤ))
    a / d = 2 * (a / 2 / d) + (if d ≤ r then 1 else 0) ∧
    a % d = r % d := by
  let r := bring (a / 2 % d) (low (a : ℤ))
  have ht : r < d+d := by
    have := Nat.mod_lt (a/2) (Nat.pos_of_ne_zero hd)
    unfold r bring
    split <;> omega
  have eq : a = r + d * (2 * (a / 2 / d)) := by
    have he := Nat.mod_add_div (a/2) d
    rw [← mul_assoc, mul_comm d 2,mul_assoc]
    unfold r bring low
    simp only [decide_eq_true_eq]
    split <;> omega
  change a/d = 2*(a/2/d) + (if d ≤ r then 1 else 0) ∧ a % d = r % d
  have hr : r / d = if d ≤ r then 1 else 0 := by
    split
    next h => rw [Nat.div_eq_of_lt_le (by simpa using h : 1*d ≤ r) (by omega : r < (1+1)*d)]
    next h => exact Nat.div_eq_of_lt (by omega)
  constructor
  · calc
      _ = (r + d * (2 * (a/2/d))) / d := congrArg (· / d) eq
      _ = _ := by rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hd),hr,add_comm]
  · exact (congrArg (· % d) eq).trans (Nat.add_mul_mod_self_left _ _ _)

theorem loop_spec (w d k a : ℕ) (hd : d ≠ 0) (hw : d.size + 1 ≤ w) (ha : a.size ≤ k) :
    loop (word w (-(d : ℤ))) (word k (a : ℤ)) =
      some (word k (↑(a/d) : ℤ),word w (↑(a%d) : ℤ),loadCost w 0 + k * DivisionDigit.cost w) := by
  induction k generalizing a with
  | zero =>
    have hz : a = 0 := by simpa using Nat.size_le.mp ha
    subst a
    simp [word,loop,load_spec w 0 (by simp)]
  | succ k ih =>
    have hsize : (a/2).size ≤ k := by
      have := Nat.size_le.mp ha
      rw [pow_succ] at this
      exact Nat.size_le.mpr (by omega)
    have h := ih (a/2) hsize
    have hr := Nat.mod_lt (a/2) (Nat.pos_of_ne_zero hd)
    let r := bring (a / 2 % d) (low (a : ℤ))
    have he : a/d = 2*(a/2/d) + (if d ≤ r then 1 else 0) := (split_num a d hd).1
    have hl : low (↑(a/d) : ℤ) = decide (d ≤ r) := by
      rw [he]
      unfold low
      by_cases hx : d ≤ r
      · simp [hx]
      · simp [hx]
    have hh : (↑(a/d) : ℤ)/2 = ↑(a/2/d) := by
      rw [he]
      split <;> push_cast <;> omega
    have hm : a%d = r%d := (split_num a d hd).2
    rw [word,loop,show (a : ℤ)/2 = ↑(a/2) by omega, h]
    simp only [Option.bind_eq_bind, Option.bind_some, DivisionDigit.execution w d _ _ hw hr]
    rw [word,hl,hh,hm,Nat.succ_mul,← Nat.add_assoc]
    rfl

def run (x y : Bits) : Option (Bits × Bits × ℕ) := do
  let (negD,t) ← WordMagnitude.neg y
  let (qs,r,u) ← loop negD x
  return (qs,r,t+u)

def cost (w : ℕ) := WordMagnitude.negCost w + (loadCost w 0 + w * DivisionDigit.cost w)

theorem execution (w a d : ℕ) (ha : a.size + 1 ≤ w) (hw : d.size + 1 ≤ w) (hd : d ≠ 0) :
    run (word w a) (word w d) = some (word w (↑(a/d) : ℤ),word w (↑(a%d) : ℤ),cost w) := by
  simp only [run, WordMagnitude.neg_all, Option.bind_eq_bind, Option.bind_some,
    loop_spec w d w a hd hw (by omega)]
  rfl

end FlatnessBits.WordDivision
