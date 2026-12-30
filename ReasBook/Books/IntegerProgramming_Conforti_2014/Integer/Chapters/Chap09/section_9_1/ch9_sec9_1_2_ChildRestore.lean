/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_JobAnswer
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathMachine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CompactSearch

namespace FlatnessBits.ChildRestore
open Binary BitRoutine FieldOps FieldBranch GraphJoin
open DescentSplice (saved)
open MatrixCommit (copyBits copy_spec)
variable {n : ℕ}

def flag := branch (tag false erase) (tag true erase)
def strip := branch copyBits copyBits
def rearrange := together (drop.seq flag) (together peek (drop.seq strip))

theorem rearranged (p z : Bits) (b : Bool) :
    rearrange.Emits (frame p ++ b :: z) (b :: (p ++ z)) := by
  have h : flag.Emits (b :: z) [b] := by
    apply selected
    cases b <;> exact tagged _ (a := erase) ⟨1,rfl⟩
  have u : strip.Emits (b :: z) z := by
    apply selected
    cases b <;> exact copy_spec _
  exact concat (chain (dropped _ _) h) (concat (peeked _ _) (chain (dropped _ _) u))

def lift (n : ℕ) := (PathMachine.routine n (n+1)).seq (DescentPacket.wrap false)
def one (n : ℕ) (f : BitRoutine) :=
  f.tail.seq (rearrange.seq (branch (lift n) erase))

theorem lifted (D : Matrix (Fin (n+1)) (Fin n) ℤ) (o : Fin (n+1) → ℤ)
    (z : Fin n → ℤ) :
    (lift n).Emits (saved D o ++ vector z) (frame (vector (restore D o z))) := by
  let p : LiftPath.Path n (n+1) := .step D o .stop
  have h : ReplayWords.input p z = saved D o ++ vector z := by
    simp only [p,ReplayWords.input,ResidualPath.encode,saved,List.append_nil]
  rw [← h]
  exact chain (PathMachine.emits p z) (DescentPacket.framed _)

theorem yes {f : BitRoutine} {xs : Bits}
    (D : Matrix (Fin (n+1)) (Fin n) ℤ) (o : Fin (n+1) → ℤ) (z : Fin n → ℤ)
    (h : f.Emits xs (false :: vector z)) :
    (one n f).Emits (frame (saved D o) ++ xs) (frame (vector (restore D o z))) :=
  chain (second _ h) (chain (rearranged _ _ _) (selected _ _ false (lifted D o z)))

theorem no (n : ℕ) {f : BitRoutine} {xs : Bits} (p : Bits) (h : f.Emits xs [true]) :
    (one n f).Emits (frame p ++ xs) [] :=
  chain (second _ h) (chain (rearranged _ _ _) (selected _ _ true ⟨1,rfl⟩))

end FlatnessBits.ChildRestore
