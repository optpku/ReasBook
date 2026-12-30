/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryRows

/-! The row counter is bounded by the full input because the right-hand
side contains one framed record per row, even in dimension zero. -/
namespace FlatnessBits.ColumnInput
open Binary Polynomial FramePair SystemFrames ColumnMachine

def rest (s : SystemReader.Input) := natural s.n ++ (entries s).flatMap (frame ∘ record)

theorem layout (s : SystemReader.Input) :
    TableOutput.input s = frame s.m.bits ++ rest s := by
  rw [TableOutput.input,rest,List.append_assoc,natural_frame]

theorem rows_le (s : SystemReader.Input) : s.m ≤ (rest s).length := by
  have h := FrameMachine.fields_le record (entries s)
  rw [count] at h
  rw [rest,List.length_append]
  omega

def rowsOf (s : SystemReader.Input) := List.ofFn (fun i ↦ s.A i)
def rhsOf (s : SystemReader.Input) := pack record (List.ofFn s.b)

theorem records (s : SystemReader.Input) :
    rest s = natural s.n ++ (matrix record (rowsOf s) ++ rhsOf s) := by
  simp only [rest,entries,List.flatMap_append,List.flatMap_assoc,matrix,rowsOf,rhsOf,pack]

def code := FrameMachine.code false false UnaryRows.code
noncomputable def solver : Solver := ⟨code,62*X+24⟩

theorem produces (s : SystemReader.Input) :
    solver.Produces (TableOutput.input s) (input record (rowsOf s) (rhsOf s)) := by
  obtain ⟨u,hu,hb⟩ := UnaryRows.linear s.m
  obtain ⟨t,ht,hc⟩ := FrameMachine.head_run false (rest s) hu
  have he : input record (rowsOf s) (rhsOf s) =
      FrameMachine.output false (List.replicate s.m true ++ [false]) ++ rest s := by
    rw [input,records,FrameMachine.output,if_neg (by decide : ¬ false = true),
      List.append_assoc,List.singleton_append,show (rowsOf s).length = s.m from List.length_ofFn]
  rw [layout,he]
  refine ⟨t,run_mono ht ?_⟩
  have hm := rows_le s
  simp only [solver,eval_add,eval_mul,eval_ofNat,eval_X,List.length_append,SignedSum.frame_size]
  omega

theorem code_eq : solver.code = code := rfl

end FlatnessBits.ColumnInput
