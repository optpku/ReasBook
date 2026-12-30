/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackFrames

namespace FlatnessBits.StackSign
open FractionExpr

def test (e : Expr) : Option (Bool × ℕ) := do
  let (p, t) ← StackEval.test e
  let (q, u) ← StackEval.test (.sub (.lit 0) e)
  return (!(p && q), t + u)

def subtotal (e : Expr) : ℕ :=
  StackEval.steps e + StackEval.steps (.sub (.lit 0) e)

theorem execution (e : Expr) :
    test e = some (decide (val e ≠ 0), subtotal e) := by
  rw [test, StackEval.test_spec, StackEval.test_spec]
  rcases lt_trichotomy (val e) 0 with h | h | h
  · simp [subtotal, val, h.not_ge, h.ne]
  · simp [subtotal, val, h]
  · simp [subtotal, val, h.not_ge, h.ne']

theorem comparison (e : Expr) :
    StackFrames.Compared (DetSign.subtotal e) (subtotal e) := by
  have h := (StackEval.stages e).2
  have g := (StackEval.stages (.sub (.lit 0) e)).2
  unfold StackFrames.Compared DetSign.subtotal subtotal
  omega

end FlatnessBits.StackSign
