/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverCertificate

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

variable (D : Shape n)

def advance (X : Shape n) (r : Fin n) : Shape n :=
  Matrix.of fun i j => if r = i then ((1 : Shape n) i j - (D * X) i j) / D i i else X i j

noncomputable def partialRows (k : ℕ) : Shape n :=
  Matrix.of fun i j => if i.val < k then D⁻¹ i j else 0

theorem start_rows : partialRows D 0 = 0 := by
  ext i j
  simp [partialRows]

theorem end_rows : partialRows D n = D⁻¹ := by
  ext i j
  simp [partialRows]

theorem diagonal_ne (hl : Lower D) (hd : IsUnit D.det) (i : Fin n) : D i i ≠ 0 := by
  have he : D.det = ∏ j, D j j := Matrix.det_of_lowerTriangular _ (fun a b h => hl a b h)
  intro h
  exact hd.ne_zero (he.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))

theorem next_rows (hl : Lower D) (hd : IsUnit D.det) (r : Fin n) :
    advance D (partialRows D r.val) r = partialRows D (r.val + 1) := by
  ext i j
  rw [advance, Matrix.of_apply]
  by_cases he : r = i
  · subst i
    rw [if_pos rfl]
    have h : (D * partialRows D r.val) r j =
        ∑ l ∈ Finset.univ.erase r, D r l * D⁻¹ l j := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [partialRows, Matrix.of_apply, lt_self_iff_false, if_false, mul_zero, zero_add]
      apply Finset.sum_congr rfl
      intro l hl'
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hl').1 with hlt|hgt
      · rw [if_pos (show l.val < r.val from hlt)]
      · rw [hl r l hgt, zero_mul, zero_mul]
    have hm := congrArg (fun M : Shape n => M r j) (Matrix.mul_nonsing_inv D hd)
    change (D * D⁻¹) r j = (1 : Shape n) r j at hm
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hm
    rw [h, ← hm, add_sub_cancel_right, partialRows, Matrix.of_apply,
      if_pos (Nat.lt_succ_self _), mul_comm, mul_div_cancel_right₀ _ (diagonal_ne D hl hd r)]
  · have h : (i.val < r.val) ↔ i.val < r.val + 1 := by omega
    simp only [if_neg he, partialRows, Matrix.of_apply, h]

end FlatnessBits.Forward
