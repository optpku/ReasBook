/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardState

namespace FlatnessBits.Forward.Elim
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

open EncodingSize
def pad {R : Type} [CommSemiring R] (l : R) := l*(l*(l+3))+l

variable (B : Shape n) (x : Fin n → ℚ) {l : ℕ}

theorem panel_bits (hs : rational_linear_system_encoding_size B x ≤ l) (k : ℕ) :
    rational_linear_system_encoding_size (panel B k) x ≤ pad l := by
  have hv : rationalVector x ≤ l := (Nat.le_add_left _ _).trans hs
  have hn := (vector_size_ge x).trans hv
  refine Nat.add_le_add ((Precision.matrix_bound _ (k := l+3) ?_).trans ?_) hv
  · intro i j
    rw [panel,Matrix.of_apply]
    split
    · have h : EncodingSize.rational (B i j) ≤ rationalVector (B i) :=
        Finset.single_le_sum (f := fun t => EncodingSize.rational (B i t))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h' : rationalVector (B i) ≤ rational_matrix_encoding_size B :=
        Finset.single_le_sum (f := fun t => rationalVector (B t))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact ((h.trans h').trans ((Nat.le_add_right _ _).trans hs)).trans (Nat.le_add_right _ _)
    · rw [Matrix.one_apply]
      apply le_trans _ (Nat.le_add_left 3 l)
      split <;> decide
  · gcongr

theorem state_bits (hs : rational_linear_system_encoding_size B x ≤ l)
    (j k : ℕ) (hk : j+k=n) (hu : IsUnit (panel B k).det) :
    (tape j k B x (panel B k)⁻¹).length ≤ cap (pad l) := by
  have hn : n ≤ l := (vector_size_ge x).trans ((Nat.le_add_left _ _).trans hs)
  have hp : l ≤ pad l := Nat.le_add_left _ _
  have ha := AxisCost.shape_length B x
  have hb := AxisCost.shape_length (panel B k)⁻¹ x
  have ht := table_bound (panel B k) x hu (panel_bits B x hs k) n
  rw [end_rows] at ht
  simp only [tape,packet,List.length_append,SystemFrames.frame_length,marks,
    List.length_replicate,cap]
  omega

end FlatnessBits.Forward.Elim
