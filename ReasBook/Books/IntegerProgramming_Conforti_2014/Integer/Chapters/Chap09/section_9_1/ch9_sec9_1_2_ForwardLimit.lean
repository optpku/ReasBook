/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardRows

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

open EncodingSize

def entryCap {R : Type} [CommSemiring R] (l : R) :=
  2 * ((l + ((l+3)*(l*(l+1)) + (l+3))) * l + 1) + 3

variable (D : Shape n) (x : Fin n → ℚ) {l : ℕ}

theorem entry_bound (hd : IsUnit D.det)
    (hs : rational_linear_system_encoding_size D x ≤ l) (i j : Fin n) :
    EncodingSize.rational (D⁻¹ i j) ≤ entryCap l := by
  let y := fun k => (1 : Shape n) k j
  have hn : n ≤ l := (vector_size_ge x).trans ((Nat.le_add_left _ _).trans hs)
  have ht (a) : EncodingSize.rational (BallSpace.pack D y a) ≤ l + 3 := by
    rcases a with ⟨r,_|k⟩
    · change EncodingSize.rational ((1 : Shape n) r j) ≤ _
      rw [Matrix.one_apply]
      apply le_trans _ (Nat.le_add_left 3 l)
      split <;> decide
    · have h : EncodingSize.rational (D r k) ≤ rationalVector (D r) :=
        Finset.single_le_sum (f := fun t => EncodingSize.rational (D r t))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h' : rationalVector (D r) ≤ rational_matrix_encoding_size D :=
        Finset.single_le_sum (f := fun t => rationalVector (D t))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      exact ((h.trans h').trans ((Nat.le_add_right _ _).trans hs)).trans (Nat.le_add_right _ _)
  have h := Central.vertex D y (l+3) ht hd i
  have he : (D⁻¹ *ᵥ y) i = D⁻¹ i j := by
    change (D⁻¹ * (1 : Shape n)) i j = _
    rw [Matrix.mul_one]
  rw [Checked.inverse_q D hd, he] at h
  apply h.trans
  unfold Central.detBits Central.dim entryCap
  gcongr
  omega

theorem table_bound (hd : IsUnit D.det)
    (hs : rational_linear_system_encoding_size D x ≤ l) (k : ℕ) :
    rational_linear_system_encoding_size (partialRows D k) x ≤ l * (l * entryCap l) + l := by
  have hv : rationalVector x ≤ l := (Nat.le_add_left _ _).trans hs
  have hn := (vector_size_ge x).trans hv
  refine Nat.add_le_add ((Precision.matrix_bound _ (k := entryCap l) ?_).trans ?_) hv
  · intro i j
    rw [partialRows,Matrix.of_apply]
    split
    · exact entry_bound D x hd hs i j
    · exact le_trans (show EncodingSize.rational 0 ≤ 3 by decide) (Nat.le_add_left _ _)
  · gcongr

end FlatnessBits.Forward
