/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Registers

/-! Unary counters for the deadline and dispatch index. The value field
models a list of marks, the second field is ghost instrumentation. Each
equation counts one list/counter transition plus its actual subcomputations.
No unit-cost multiplication, exponentiation or list length primitive. -/
namespace CuttingStockProblem.Cells820.Control
open Polynomial

def count {α : Type} : List α → ℕ × ℕ
  | [] => (0,1)
  | _::l => let r := count l; (r.1+1,r.2+1)

theorem count_eq {α : Type} (l : List α) : count l = (l.length,l.length+1) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [count,ih]

def push (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n,1)
  | k+1 => let r := push n k; (r.1+1,r.2+1)

theorem push_eq (n k : ℕ) : push n k = (n+k,k+1) := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [push,ih,Nat.add_assoc]

def times (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | a+1 =>
    let t := times b a
    let r := push t.1 b
    (r.1,t.2+r.2+1)

theorem times_eq (b a : ℕ) : times b a = (a*b,a*(b+2)+1) := by
  induction a with
  | zero => simp [times]
  | succ _ ih => simp only [times,ih,push_eq,Nat.succ_mul,Prod.mk.injEq,true_and]; omega

def raiseU (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 =>
    let t := raiseU b n
    let r := times b t.1
    (r.1,t.2+r.2+1)

noncomputable def powerCost (S : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => C 1
  | n+1 => powerCost S n + (S^n * (S+C 2) + C 1) + C 1

theorem raise_spec (S : Polynomial ℕ) (b L n : ℕ) (h : b ≤ S.eval L) :
    (raiseU b n).1 = b^n ∧ (raiseU b n).2 ≤ (powerCost S n).eval L := by
  induction n with
  | zero => simp [raiseU,powerCost]
  | succ n ih =>
    simp only [raiseU,ih.1,times_eq,powerCost,eval_add,eval_mul,eval_C,eval_pow,pow_succ]
    exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add ih.2
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.add_le_add_right h _)) _)) _⟩

def deadline (b : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0,1)
  | (n,c)::l =>
    let x := raiseU b n
    let y := times x.1 c
    let z := deadline b l
    let r := push z.1 y.1
    (r.1,x.2+y.2+z.2+r.2+1)

noncomputable def clockCost (S : Polynomial ℕ) : List (ℕ × ℕ) → Polynomial ℕ
  | [] => C 1
  | (n,c)::l => powerCost S n + (C c * (S^n+C 2) + C 1) +
      clockCost S l + (C c * S^n + C 1) + C 1

theorem deadline_spec (S : Polynomial ℕ) (b L : ℕ) (h : b ≤ S.eval L) (ts : List (ℕ × ℕ)) :
    (deadline b ts).1 = (ts.map (fun t => t.2*b^t.1)).sum ∧
    (deadline b ts).2 ≤ (clockCost S ts).eval L := by
  induction ts with
  | nil => simp [deadline,clockCost]
  | cons t l ih =>
    obtain ⟨n,c⟩ := t
    obtain ⟨hv,hc⟩ := raise_spec S b L n h
    simp only [deadline,hv,times_eq,push_eq,clockCost,eval_add,eval_mul,eval_C,eval_pow,
      List.map_cons,List.sum_cons]
    refine ⟨by rw [ih.1,Nat.add_comm],?_⟩
    have hp := Nat.pow_le_pow_left h n
    gcongr
    exact ih.2

end CuttingStockProblem.Cells820.Control
