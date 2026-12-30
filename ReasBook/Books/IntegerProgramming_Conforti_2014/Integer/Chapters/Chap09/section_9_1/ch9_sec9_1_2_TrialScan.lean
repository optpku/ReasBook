/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialTransport
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialCover
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialCheck

namespace FlatnessBits.TrialScan
open Binary BitRoutine FieldOps GraphJoin FrameDet RationalGrid FlatnessGeometry
open FieldBranch (branch selected)
open MatrixCommit (copyBits copy_spec)
open scoped Matrix
attribute [local irreducible] TrialTransport.write TrialCheck.test
variable {m n : ℕ}

def scan : List (Data n) → BitRoutine
  | [] => erase
  | p :: ps => (together (drop.seq (TrialCheck.test p.1 p.2)) copyBits).seq
      (branch (scan ps) (peek.seq (TrialTransport.write p.1 p.2)))

def answer (u : Point n) (z : Frame n) (p : Data n) :=
  system (innerMatrix p.1 * Checked.shapeInverse (FrameDet.matrix u z))
    (u + FrameDet.matrix u z *ᵥ p.2)

theorem accepted (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (u : Point n) (z : Frame n) (hd : IsUnit (FrameDet.matrix u z).det)
    (xs : List (Data n)) (hw : ∃ p ∈ xs, ExactRounding.check A b p.1 p.2 = true) :
    ∃ p : Data n, ExactRounding.check A b p.1 p.2 = true ∧
      (scan xs).Emits (SimplexRows.packet u z (system A b)) (answer u z p) := by
  induction xs with
  | nil => simp at hw
  | cons p ps ih =>
    have ht := chain (dropped (SimplexScore.data u z) (system A b)) (TrialCheck.checked p.1 p.2 A b)
    rw [scan]
    by_cases he : ExactRounding.check A b p.1 p.2 = true
    · rw [he] at ht
      refine ⟨p,he,chain (concat ht (copy_spec _)) ?_⟩
      exact selected _ _ true (chain (peeked _ _) (TrialTransport.emitted p.1 p.2 u z hd))
    · rw [Bool.eq_false_iff.mpr he] at ht
      obtain ⟨q,hq,ok⟩ := hw
      rcases List.mem_cons.mp hq with rfl | hq
      · contradiction
      obtain ⟨w,hw,hr⟩ := ih ⟨q,hq,ok⟩
      exact ⟨w,hw,chain (concat ht (copy_spec _)) (selected _ _ false hr)⟩

end FlatnessBits.TrialScan
