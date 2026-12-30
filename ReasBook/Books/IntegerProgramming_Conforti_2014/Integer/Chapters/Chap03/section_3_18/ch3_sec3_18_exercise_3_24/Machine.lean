/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.Equality

/-! Composition with the chapter's ordinary polynomial-time LP interface.
A solver's time polynomial need not include its output size polynomial. -/
namespace Equal324
open ChapterOneCheck LPCalls Polynomial

abbrev Routine := PolynomialTimeMap Query Reply Query.bits Reply.bits

def invoke (a : Routine) : Solver := fun q => (a.toFun q,a.runtime q)

lemma invoke_timed (a : Routine) :
    Timed (invoke a) (a.timeBound+a.outputSizeBound) := by
  intro q
  rw [eval_add]
  exact Nat.add_le_add (a.runtime_le q) (a.outputSize_le q)

structure Input where
  n : ℕ
  left : System n
  right : System n

def solve (a : Routine) (i : Input) := run (invoke a) i.left i.right

noncomputable def machine (a : Routine) :
    PolynomialTimeMap Input Bool (fun i => bits i.left i.right) (fun _ => 1) where
  toFun i := (solve a i).yes
  runtime i := (solve a i).total
  timeBound := time (a.timeBound+a.outputSizeBound)
  runtime_le i := by
    have h := cost (invoke_timed a) i.left i.right
    have hm := rows i.left i.right
    have hn := rows i.right i.left
    rw [flip] at hn
    have hs := h.1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add hm hn))
    simpa only [time,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,Run.total,solve,
      overhead,localBound,move,QueryBits.bound] using Nat.add_le_add hs h.2
  outputSizeBound := 1
  outputSize_le _ := by simp

theorem machine_spec (a : Routine) (h : ∀ q, Answers q (a.toFun q)) (i : Input) :
    ((machine a).toFun i = true ↔ region i.left = region i.right) ∧
    (solve a i).calls = i.right.m+i.left.m ∧
    (machine a).runtime i ≤ (time (a.timeBound+a.outputSizeBound)).eval (bits i.left i.right) :=
  exercise_3_24 (solve := invoke a) h (invoke_timed a) _ _

end Equal324
