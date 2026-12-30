/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathMachine

/-! Read the terminal dimension on the tape. The unary selector is the
same one used for finite dispatch elsewhere in the chapter. -/
namespace FlatnessBits.PathRoute
open Polynomial
open SelectMatrix (index table dispatch)
open PathMachine (routine allowance bounded)
open ReplayWords (input size)
variable {k n : ℕ}

def packet (p : LiftPath.Path k n) (z : Fin k → ℤ) := index k ++ input p z

theorem length (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    (packet p z).length = k+1+2*size p z := by
  simp [packet,index,ReplayWords.length]
  omega

def code (n : ℕ) := table (n+1) fun i ↦ (routine i.val n).code

/-- Dispatch takes one instruction per index bit, including the terminator. -/
theorem routed (p : LiftPath.Path k n) (z : Fin k → ℤ) {ys : Bits} {l t : ℕ}
    (h : run (routine k n).code (input p z) l = some (ys, t)) :
    run (code n) (packet p z) (l+(k+1)) = some (ys,t+(k+1)) :=
  dispatch (fun i : Fin (n+1) ↦ (routine i.val n).code) ⟨k,Nat.lt_succ_of_le p.dimension⟩ h

def machine (n : ℕ) : BitRoutine where
  code := code n
  fuel := fun l ↦ allowance (fun d ↦ routine d n) n l+l
  polynomial := by
    obtain ⟨q,hq,_⟩ := bounded (fun d ↦ routine d n) n
    exact ⟨q+X,fun l ↦ by rw [eval_add,hq,eval_X]⟩

theorem exact (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    ∃ t, PathMachine.evaluate k n (input p z) = some (vector (p.apply z),t) ∧
      run (code n) (packet p z) ((machine n).fuel (packet p z).length) =
        some (vector (p.apply z),t+(k+1)) := by
  obtain ⟨t,ht⟩ := PathMachine.emits p z
  refine ⟨t,?_,run_mono (routed p z ht) ?_⟩
  · rw [PathMachine.evaluate,IndexedCode.compute,IndexedCode.exact_run];exact ht
  · obtain ⟨q,hq,hb⟩ := bounded (fun d ↦ routine d n) n
    change _ ≤ allowance (fun d ↦ routine d n) n _ + _
    rw [← hq]
    apply Nat.add_le_add
    · refine le_trans (hb k p.dimension _) ?_
      rw [← hq]
      exact evalMono q (by rw [packet,List.length_append];omega)
    · rw [length];omega

def answer (n : ℕ) := FieldBranch.tag false (machine n)

theorem overhead (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    ∃ t, PathMachine.evaluate k n (input p z) = some (vector (p.apply z),t) ∧
      IndexedCode.compute (answer n) (packet p z) =
        some (false :: vector (p.apply z),t+(k+1)+1) := by
  obtain ⟨t,he,h⟩ := exact p z
  refine ⟨t,he,?_⟩
  rw [IndexedCode.compute,IndexedCode.exact_run]
  have hh := (ProgramChain.relocated [.emit false 1] (code n) {left := packet p z}
    ((machine n).fuel (packet p z).length)).trans h
  have hs : ProgramChain.Steps (answer n).code {left := packet p z}
      ⟨1,packet p z,[],[false]⟩ 1 :=
    ProgramChain.step (i := .emit false 1) rfl rfl ProgramChain.stop
  exact hs (SignBranch.write_prefix [false] hh)

theorem positive (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    (answer n).Emits (packet p z) (false :: vector (p.apply z)) := by
  obtain ⟨t,_,h⟩ := exact p z
  exact FieldBranch.tagged false (a:=machine n) ⟨_,h⟩

/-- One fixed program per original dimension, timed from the tagged input to
the positive answer in the search encoding. The bound uses textbook size. -/
theorem certified (n : ℕ) :
    ∃ q : Polynomial ℕ, ∀ {k} (p : LiftPath.Path k n) (z : Fin k → ℤ),
      ∃ t, IndexedCode.compute (answer n) (packet p z) =
        some (false :: vector (p.apply z),t) ∧
        run (answer n).code (packet p z) (q.eval (size p z)) =
          some (false :: vector (p.apply z),t) ∧
        (false :: vector (p.apply z)).length < t ∧ t ≤ q.eval (size p z) := by
  obtain ⟨r,hr⟩ := (answer n).polynomial
  refine ⟨r.comp (C (n+1)+2*X),fun {k} p z ↦ ?_⟩
  obtain ⟨t,ht,hl,hu⟩ := BitRoutine.measured (positive p z)
  have hb : (answer n).fuel (packet p z).length ≤
      (r.comp (C (n+1)+2*X)).eval (size p z) := by
    rw [← hr,eval_comp,eval_add,eval_C,eval_mul,eval_ofNat,eval_X,length]
    exact evalMono r (Nat.add_le_add_right (Nat.succ_le_succ p.dimension) _)
  refine ⟨t,?_,run_mono ht hb,hl,hu.trans hb⟩
  rw [IndexedCode.compute,IndexedCode.exact_run]
  exact ht

end FlatnessBits.PathRoute
