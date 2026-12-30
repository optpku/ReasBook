/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LineNearest

namespace FlatnessBits.LineSharp
open Binary BitRoutine RowArithmetic GraphJoin EllipsoidLine LineNearest
open FieldBranch (branch selected tagged tag)
attribute [local irreducible] nearest narrow RowAccess.cell IntegerRows.rhs

def source := AttachWord.routine (frame [])
def choose := branch (tag false nearest) (tag true (constInt 1))
def routine := source.seq ((together ((RowAccess.cell (0 : Fin 1)).seq narrow)
  (IntegerRows.rhs 1)).seq choose)

theorem one (z : ℤ) : vector (fun _ : Fin 1 => z) = integer z := by
  simp [vector,List.ofFn_succ]

theorem solve_bits (C : Shape) (a : Center) :
    routine.Emits (system C a) (encodeAnswer (solve C a)) := by
  have hi : source.Emits (system C a) (RowAccess.indexed (0 : Fin 1).val (system C a)) :=
    AttachWord.emits _ _
  have hx := chain (RowAccess.cell_spec C a 0 0) (LineNearest.compare _)
  have hy := IntegerRows.right C a 0
  refine chain hi (chain (concat hx hy) ?_)
  unfold solve
  by_cases h : |C 0 0| ≤ 2
  · rw [decide_eq_false (not_not.mpr h),if_pos h,encodeAnswer,one]
    exact selected _ _ false (tagged false (evaluated _))
  · rw [decide_eq_true h,if_neg h,encodeAnswer,one]
    exact selected _ _ true (tagged true (constant _ _))

theorem correct : ∃ q : Solver, EllipsoidCorrect q 1 := by
  obtain ⟨p,hp⟩ := routine.polynomial
  refine ⟨⟨routine.code,p⟩,?_⟩
  intro C a hc
  obtain ⟨c,he⟩ := solve_correct C a hc
  refine ⟨c,?_⟩
  rw [← he]
  exact to_solver p hp (solve_bits C a)

end FlatnessBits.LineSharp
