/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UpdateTrial

namespace FlatnessBits.UpdateRoot
open Binary BitRoutine GraphJoin FieldBranch FieldOps RowArithmetic
open DescentPacket (wrap framed)
open MatrixCommit (copyBits copy_spec)

attribute [local irreducible] select

def next := RowDigit.combine select (RowDigit.combine arg tailMarks)
def guard := together (rest.seq PortBatch.test) copyBits
def body := guard.seq (branch (tag false peek) (tag true next))

theorem guarded (n a w : ℕ) :
    guard.Emits (state n a w) ((!(List.replicate w true).isEmpty) :: state n a w) :=
  concat (chain (remaining n a w) (PortBatch.tested _)) (copy_spec _)

theorem more (n a w : ℕ) :
    body.Emits (state n a (w + 1)) (true :: state n (improve n a w) w) := by
  have h := guarded n a (w + 1)
  rw [List.replicate_succ] at h
  refine chain h (selected _ _ true (tagged true ?_))
  exact concat (chain (select_ok n a w) (framed _))
    (concat (chain (arg_ok n a _) (framed _)) (pop n a w))

theorem done (n a : ℕ) : body.Emits (state n a 0) (false :: integer a) :=
  chain (guarded n a 0) (selected _ _ false (tagged false (peeked _ _)))

theorem shrink {n a w : ℕ} (hl : a ≤ n.sqrt) (hu : n.sqrt < a + 2 ^ (w + 1)) :
    improve n a w ≤ n.sqrt ∧ n.sqrt < improve n a w + 2 ^ w := by
  rw [pow_succ] at hu
  simp only [improve,← Nat.sqrt_lt]
  split <;> omega

theorem int_length (n : ℕ) : (integer n).length = 2 * n.size + 2 := by
  simp [integer,natural_length,Nat.add_assoc]

theorem state_length (n a w : ℕ) :
    (state n a w).length = 4 * a.size + 4 * n.size + w + 10 := by
  simp only [state,List.length_append,SystemFrames.frame_length,int_length,List.length_replicate]
  omega

theorem fits {n a w k : ℕ} (hl : a ≤ n.sqrt) (hw : w ≤ k) :
    (state n a w).length ≤ RowLoop.width (state n 0 k).length := by
  rw [RowLoop.width,state_length,state_length]
  have := Nat.size_le_size (hl.trans (Nat.sqrt_le_self n))
  omega

end FlatnessBits.UpdateRoot
