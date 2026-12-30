/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardTick

namespace FlatnessBits.Forward
open scoped Matrix
open FlatnessSupport BallGain Columns
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose AxisVisit.each AxisProduct.entry
  FieldOffset.cell FieldOffset.offset AxisInverse.sameIndex GaugeProduct.difference
  UpdateCode.totalDiv
variable {n : ℕ}

attribute [local irreducible] body
def cap {R : Type} [CommSemiring R] (l : R) :=
  2*l+1 + (2*l+1 + (2*(7*l+2)+1 + (7*(l*(l*entryCap l)+l)+2)))

variable (D : Shape n) (x : Fin n → ℚ) {l : ℕ}

theorem tape_bound (hd : IsUnit D.det) (hs : rational_linear_system_encoding_size D x ≤ l)
    (j k : ℕ) (hk : j + k = n) :
    (tape j k D x (partialRows D k)).length ≤ cap l := by
  have hn : n ≤ l := (vector_size_ge x).trans ((Nat.le_add_left _ _).trans hs)
  have ha := AxisCost.shape_length D x
  have hb := AxisCost.shape_length (partialRows D k) x
  have ht := table_bound D x hd hs k
  simp only [tape,packet,List.length_append,SystemFrames.frame_length,marks,
    List.length_replicate,cap]
  omega

theorem run_path (hl : Lower D) (hd : IsUnit D.det)
    (hs : rational_linear_system_encoding_size D x ≤ l)
    (j k : ℕ) (hk : j + k = n) :
    RowLoop.Path body (cap l) j (tape j k D x (partialRows D k))
      (tape 0 n D x (partialRows D n)) := by
  induction j generalizing k with
  | zero =>
    rw [show k = n by omega]
    exact RowLoop.zero _ _ _
  | succ j ih =>
    let r : Fin n := ⟨k,by omega⟩
    have h := step D x (partialRows D r.val) r j
    rw [next_rows D hl hd r] at h
    have hm := RowLoop.one h (tape_bound D x hd hs (j+1) k hk)
    simpa only [Nat.add_comm 1 j] using RowLoop.join hm (ih (k+1) (by omega))

end FlatnessBits.Forward
