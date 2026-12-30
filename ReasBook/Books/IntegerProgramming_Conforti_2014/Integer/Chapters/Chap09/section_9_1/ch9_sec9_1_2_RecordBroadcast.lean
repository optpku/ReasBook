/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RecordCount
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RepeatBlock
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionSources

/-! Build the second input of each candidate row from a single stream of
framed values. The repetition count is obtained by scanning the same input. -/
namespace FlatnessBits.RecordBroadcast
open Binary Polynomial ProjectionSources ProjectionPairs
open BitRoutine (chain dup first second rev from_solver to_solver)

def each (a : BitRoutine) : BitRoutine where
  code := FrameMachine.code true false a.code
  fuel := fun n ↦ n*(2*n+4*a.fuel n+2)+2
  polynomial := by
    obtain ⟨p,hp⟩ := a.polynomial
    exact ⟨X*(2*X+4*p+2)+2,fun n ↦ by
      simp only [eval_add,eval_mul,eval_ofNat,eval_X,hp]⟩

theorem traverse {α : Type} {a : BitRoutine} (get put : α → Bits) (xs : List α)
    (h : ∀ x, a.Emits (get x) (put x)) :
    (each a).Emits (xs.flatMap (frame ∘ get)) (xs.flatMap put) := by
  obtain ⟨p,hp⟩ := a.polynomial
  have hs := FrameMachine.list_spec false get put xs (fun x ↦ to_solver p hp (h x))
  refine from_solver rfl ?_ hs
  intro n
  simp only [each,FrameMachine.listSolver,eval_add,eval_mul,eval_ofNat,eval_X,hp]

def repeatWord := (BitRoutine.head true BitRoutine.reverse).seq RepeatBlock.routine

theorem copies (k : ℕ) (x : Bits) :
    repeatWord.Emits (frame x ++ List.replicate k true) ((List.replicate k x).flatten ++ x) :=
  chain (first true _ (rev x)) (RepeatBlock.emits k x)

def broadcast := BitRoutine.duplicate.seq (RecordCount.routine.tail.seq repeatWord)

theorem emits (xs : List Bits) :
    broadcast.Emits (xs.flatMap frame)
      ((List.replicate xs.length (xs.flatMap frame)).flatten ++ xs.flatMap frame) :=
  chain (dup _) (chain (second _ (RecordCount.emits xs)) (copies _ _))

private theorem flatten (n : ℕ) (xs : List Bits) :
    (List.replicate n xs).flatten.flatMap frame =
      (List.replicate n (xs.flatMap frame)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,List.flatMap_append,ih,
      List.replicate_succ,List.flatten_cons]

theorem right_table {m : ℕ} (f : Fin m → Bits) :
    broadcast.Emits (((List.finRange m).map f).flatMap frame)
      (((candidates m).map (f ∘ right)).flatMap frame) := by
  rw [← List.map_map,right_candidates,List.map_append,List.map_flatten,List.map_replicate,
    List.flatMap_append,flatten]
  simpa only [List.length_map,List.length_finRange] using emits ((List.finRange m).map f)

end FlatnessBits.RecordBroadcast
