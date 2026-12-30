/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.ValueLP

/-! Exercise 3.24 with the dense LP program in place of a solver input. -/
namespace Equal324
open ChapterOneCheck LPCalls EllipsoidCut.Grid.Objective Polynomial

def execute (a b : Phase) (i : Input) : Run :=
  run (Dense.solver a b) i.left i.right

/-- No iteration over a potentially huge binary dimension is required
when there are no inequalities on either side. -/
theorem no_rows (a b : Phase) (i : Input) (hl : i.left.m = 0) (hr : i.right.m = 0) :
    (execute a b i).yes = true ∧ (execute a b i).calls = 0 ∧
    (execute a b i).solver = 0 ∧ (execute a b i).other = 1+1+bits i.left i.right+2 := by
  have h (s t : System i.n) (e : t.m = 0) :
      all (ask (Dense.solver a b) s t) = ⟨true,0,0,1⟩ := by
    have he : List.finRange t.m = [] := List.length_eq_zero_iff.mp (by simp [e])
    rw [all,he]
    rfl
  simp only [execute,run,h i.left i.right hr,h i.right i.left hl,combine]
  exact ⟨rfl,trivial,trivial,trivial⟩

def Solves (a b : Phase) (p : Polynomial ℕ) := ∀ i : Input,
    ((execute a b i).yes = true ↔ region i.left = region i.right) ∧
    (execute a b i).calls = i.right.m+i.left.m ∧
    (execute a b i).total ≤ (time p).eval (bits i.left i.right)

theorem of_dense {a b : Phase} {p : Polynomial ℕ} (hc : Correct (Dense.solver a b))
    (ht : Timed (Dense.solver a b) p) : Solves a b p :=
  fun i => exercise_3_24 hc ht i.left i.right

theorem end_to_end : ∃ a b : Phase, ∃ p : Polynomial ℕ, Solves a b p := by
  obtain ⟨a,b,p,hc,ht⟩ := Dense.certified
  exact ⟨a,b,p,of_dense hc ht⟩

/-- The same execution gives a chapter-one polynomial-time map. -/
theorem compiled : ∃ a b : Phase,
    ∃ f : PolynomialTimeMap Input Bool (fun i => bits i.left i.right) (fun _ => 1),
    ∀ i, f.toFun i = (execute a b i).yes ∧ f.runtime i = (execute a b i).total ∧
      (f.toFun i = true ↔ region i.left = region i.right) := by
  obtain ⟨a,b,p,hc,ht⟩ := Dense.certified
  exact ⟨a,b,machine (Dense.routine a b p ht),fun i => ⟨rfl,rfl,(of_dense hc ht i).1⟩⟩

end Equal324
