/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.Time
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.Machine

/-! Composing (4.7) with a polynomial-time rational LP algorithm, including
both its time and output-size bounds. Output is an arc incidence bit vector. -/
namespace Path412
open LPCalls Polynomial
open Equal324 (Routine invoke invoke_timed)

abbrev ArcSet := Σ m, Vector Bool m

def answer (a : Routine) (d : Net) : ArcSet := ⟨d.m,(run d (invoke a)).arcs⟩

noncomputable def machine (a : Routine) :
    PolynomialTimeMap Net ArcSet bits (fun y => y.1.size+y.1+1) where
  toFun := answer a
  runtime d := (run d (invoke a)).solver + (run d (invoke a)).other
  timeBound := time (a.timeBound+a.outputSizeBound)
  runtime_le d := by
    have h := cost d (invoke_timed a)
    have ha := Nat.add_le_add (arc_bound d) (le_refl 1)
    have b := Nat.add_le_add (h.1.trans (Nat.mul_le_mul_right _ ha))
      (h.2.trans (Nat.add_le_add ha (Nat.mul_le_mul_right _ ha)))
    simpa only [time,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,eval_comp,
      visit,build,width,side,Equal324.move,QueryBits.bound] using b
  outputSizeBound := X+X+1
  outputSize_le d := by
    simp only [answer,eval_add,eval_X,eval_one]
    have := arc_bound d
    have := ChapterOneCheck.size_le d.m
    omega

theorem machine_spec (a : Routine) (h : ∀ q, Answers q (a.toFun q)) (d : Net) (g : Given d) :
    (∃ p, (graph d).IsShortestStPath p ∧
      ∀ i : Fin d.m, ((machine a).toFun d).2.get i = true ↔ i ∈ p) ∧
    (run d (invoke a)).calls = d.m+1 ∧
    (machine a).runtime d ≤ (time (a.timeBound+a.outputSizeBound)).eval (bits d) :=
  remark_4_12 d g (solve := invoke a) h (invoke_timed a)

end Path412
