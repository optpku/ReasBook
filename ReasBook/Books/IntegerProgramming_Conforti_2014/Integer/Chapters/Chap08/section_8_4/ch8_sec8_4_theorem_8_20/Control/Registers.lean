/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Charges

/-! Binary registers are viewed least significant bit first. A transition reads
two low bits (missing bits are zero), applies the finite carry table and
conses one output bit. Zero tests inspect the empty digit list. Costs are
transition counts, not the running time of Lean's host Nat implementation. -/
namespace CuttingStockProblem.Cells820.Control

def addBits (x y c : ℕ) : ℕ × ℕ :=
  if x = 0 ∧ y = 0 then (c,1)
  else
    let d := x%2 + y%2 + c
    let r := addBits (x/2) (y/2) (d/2)
    (2*r.1 + d%2, r.2+1)
termination_by x+y
decreasing_by omega

theorem add_spec (x y c : ℕ) (hc : c ≤ 1) (w : ℕ) (hx : x < 2^w) (hy : y < 2^w) :
    (addBits x y c).1 = x+y+c ∧ (addBits x y c).2 ≤ w+1 := by
  induction w generalizing x y c with
  | zero =>
    simp only [pow_zero] at hx hy
    rw [addBits, if_pos (by omega)]
    simp [show x = 0 by omega,show y = 0 by omega]
  | succ w ih =>
    rw [addBits]
    split
    · simp only; omega
    · rw [pow_succ] at hx hy
      obtain ⟨hv,ht⟩ := ih (x/2) (y/2) ((x%2+y%2+c)/2) (by omega) (by omega) (by omega)
      simp only
      omega

def half (x y : ℕ) : ℕ × ℕ :=
  let r := addBits x y 0
  (r.1/2, r.2+1)

def advance (x : ℕ) := addBits x 0 1

theorem half_spec (x y w : ℕ) (hx : x < 2^w) (hy : y < 2^w) :
    (half x y).1 = (x+y)/2 ∧ (half x y).2 ≤ w+2 := by
  obtain ⟨h,k⟩ := add_spec x y 0 (by decide) w hx hy
  exact ⟨by simp [half,h],Nat.succ_le_succ k⟩

theorem advance_spec (x w : ℕ) (hx : x < 2^w) :
    (advance x).1 = x+1 ∧ (advance x).2 ≤ w+1 :=
  add_spec x 0 1 le_rfl w hx (by positivity)

/-- One transition per digit inspected, including the final digit or zero. -/
def depth (x : ℕ) : ℕ × ℕ :=
  if x < 2 then (1,1)
  else
    let r := depth (x/2)
    (r.1+1,r.2+1)
termination_by x
decreasing_by omega

theorem depth_spec (x : ℕ) : depth x = (x.log2+1,x.log2+1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [depth]
    split
    · interval_cases x <;> decide
    · rw [ih (x/2) (by omega),Nat.log2_def x, if_pos (by omega)]

/-- Demand fields are a linked sequence in input order. -/
def total : List ℕ → ℕ × ℕ
  | [] => (0,1)
  | a::l =>
    let t := total l
    let r := addBits a t.1 0
    (r.1,r.2+t.2+1)

theorem total_spec (l : List ℕ) (w : ℕ) (h : l.sum < 2^w) :
    (total l).1 = l.sum ∧ (total l).2 ≤ l.length*(w+2)+1 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.sum_cons] at h
    obtain ⟨hv,ht⟩ := ih (by omega)
    obtain ⟨he,hc⟩ := add_spec a (total l).1 0 (by decide) w (by omega) (by omega)
    simp only [total,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

end CuttingStockProblem.Cells820.Control
