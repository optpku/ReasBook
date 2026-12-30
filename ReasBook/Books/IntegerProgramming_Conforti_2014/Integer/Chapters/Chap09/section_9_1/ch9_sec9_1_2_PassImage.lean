/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassPipeline

namespace FlatnessBits.IntegerTable.Passes
open scoped Matrix
open Conforti96 RationalSweep RationalAdjacent RationalOrthogonal
open Polynomial AxisCost RestoreSize
open Binary BitRoutine FieldOps
open SharpState (state)
open QueueCount (marks)
open RowDigit (combine)
open GraphJoin (together concat)
open DescentPacket (framed)
open FieldBranch (branch tagged selected)
open MatrixCommit (copyBits copy_spec)
open Forward (dec_ok)
open Columns
variable {n : ℕ}


open WitnessDecode

theorem image_uniform : ∃ s : Solver, ∀ d, ImageCorrect s d :=
  Forward.Elim.uniform_iff_image.mp remark_9_9

/-- In the original affine-image convention the same machine computes every
dimension. Its actual cost includes the change of representation. -/
theorem image_paid : ∃ (s : Solver) (p : Polynomial ℕ),
    (∀ d, ImageCorrect s d) ∧
    ∀ {d : ℕ} (M : Shape d) (x : Fin d → ℚ), IsUnit M.det →
    ∃ c : WitnessDecode.Sharp (rational_ellipsoid M x),
      imageRun s x M = some c ∧
      raw s (system M x) = some (encodeSharp c,charge s (system M x)) ∧
      (encodeSharp c).length < charge s (system M x) ∧
      (system M x).length + charge s (system M x) + (encodeSharp c).length ≤
        p.eval (rational_ellipsoid_encoding_size x M) ∧
      ∀ l, IndexedCode.evalCode s.code (system M x) l =
        if charge s (system M x) ≤ l then some (encodeSharp c,charge s (system M x)) else none := by
  obtain ⟨s,hs⟩ := image_uniform
  refine ⟨s,(X+s.bound+s.bound).comp (7*X+2),hs,?_⟩
  intro d M x hm
  obtain ⟨c,hc,he,hl⟩ := image_exact (hs d) M x hm
  refine ⟨c,hc,he,hl,?_,?_⟩
  · have hi (l : ℕ) : (7*X+2 : Polynomial ℕ).eval l = 7*l+2 := by simp
    rw [eval_comp,hi,rational_ellipsoid_encoding_size,Nat.add_comm (EncodingSize.rationalVector x)]
    apply le_trans _ (evalMono (X+s.bound+s.bound) (shape_length M x))
    rw [eval_add,eval_add,eval_X]
    have ht := charge_le s (system M x)
    exact Nat.add_le_add (Nat.add_le_add le_rfl ht) (hl.le.trans ht)
  · intro l
    rw [IndexedCode.exact_run]
    exact ChapterNineCost.single he l

theorem original_99 : ∀ d, Nonempty (RationalEllipsoidFlatnessAlgorithm d) := by
  obtain ⟨s,hs⟩ := image_uniform
  exact fun d => original_99_of_image ⟨s,hs d⟩

end FlatnessBits.IntegerTable.Passes
