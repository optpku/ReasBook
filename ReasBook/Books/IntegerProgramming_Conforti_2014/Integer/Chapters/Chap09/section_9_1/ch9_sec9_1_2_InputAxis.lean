/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemLookup
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BinaryClock

namespace FlatnessBits.InputAxis
open Binary Polynomial BitRoutine QueueCount SystemOffsets
open ProgramChain (Steps step stop)
variable {m n : ℕ}

theorem prefix_run (k : ℕ) (xs acc : Bits) :
    execute BinaryClock.readMarks.code (2 * k + 2) ⟨0,marks k ++ false :: xs,[],acc⟩ =
      some (acc.reverse ++ marks k,2 * k + 2) := by
  induction k generalizing acc with
  | zero => rw [show marks 0 = [] by rfl,List.append_nil]; rfl
  | succ k ih =>
    have hh : Steps BinaryClock.readMarks.code
        ⟨0,true :: (marks k ++ false :: xs),[],acc⟩
        ⟨0,marks k ++ false :: xs,[],true :: acc⟩ 2 :=
      step rfl rfl (step rfl rfl stop)
    rw [QueueCount.succ,show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append]
      using hh (ih _)

def height := (unary 0).seq BinaryClock.readMarks
def breadth := FieldOps.drop.seq height

theorem read_count (k : ℕ) (xs : Bits) (h : k ≤ xs.length) :
    height.Emits (natural k ++ xs) (marks k) := by
  refine chain (expand 0 k xs (by omega)) ⟨_,run_mono (prefix_run k xs []) ?_⟩
  simp only [BinaryClock.readMarks,marks,List.length_append,List.length_replicate,List.length_cons]
  omega

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem rows : height.Emits (system A b) (marks m) := by
  rw [layout,List.append_assoc]
  apply read_count
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    rw [List.length_append]
    exact (width A b 0).1.trans (Nat.le_add_left _ _)

theorem columns (h : 0 < m ∨ n = 0) : breadth.Emits (system A b) (marks n) := by
  rw [layout,List.append_assoc,FramePair.natural_frame m]
  refine chain (FieldOps.dropped _ _) (read_count _ _ ?_)
  rcases h with hm | hn
  · exact (width A b ⟨0,hm⟩).2
  · omega

def digits : BitRoutine :=
  ⟨EmitNatural.code,fun l => 7 * l + 5,⟨7 * X + 5,by intro l; simp⟩⟩

def binary := UnaryValue.routine.seq digits

theorem encoded (k : ℕ) : binary.Emits (marks k) (natural k) := by
  refine chain (UnaryValue.emits k) ?_
  have he := FramePair.unsigned_spec (k.size + 1) k (Nat.le_succ _)
  rw [EmitNatural.padded] at he
  exact from_solver (a:=digits) (p:=FramePair.unsigned) rfl
    (by intro u; simp [FramePair.unsigned,digits]) he

end FlatnessBits.InputAxis
