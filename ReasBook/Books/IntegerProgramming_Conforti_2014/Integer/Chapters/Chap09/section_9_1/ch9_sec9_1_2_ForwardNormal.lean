/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardStages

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

/-- The first k rows of the normal equations, completed by identity rows. -/
def panel (B : Shape n) (k : ℕ) : Shape n :=
  Matrix.of fun i j => if i.val < k then B i j else (1 : Shape n) i j

theorem panel_zero (B : Shape n) : panel B 0 = 1 := by ext; simp [panel]
theorem panel_full (B : Shape n) : panel B n = B := by ext; simp [panel]

theorem panel_unit (A : Shape n) (ha : IsUnit A.det) (k : ℕ) :
    IsUnit (panel (Aᵀ * A) k).det := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hq : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun he i
    by_cases hk : i.val < k
    · have hr : ((Aᵀ * A) *ᵥ v) i = 0 := by
        simpa only [Matrix.mulVec,dotProduct,panel,Matrix.of_apply,if_pos hk,Pi.zero_apply] using hi
      rw [hr,mul_zero]
    · have hr : ((1 : Shape n) *ᵥ v) i = 0 := by
        simpa only [Matrix.mulVec,dotProduct,panel,Matrix.of_apply,if_neg hk,Pi.zero_apply] using hi
      rw [Matrix.one_mulVec] at hr
      rw [hr,zero_mul]
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,
    dotProduct_self_eq_zero] at hq
  exact ha.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,hq⟩)

theorem panel_mul (B X : Shape n) (r i j : Fin n) :
    (panel B (r.val+1) * X) i j =
      if i = r then (B * X) i j else (panel B r.val * X) i j := by
  by_cases he : i = r
  · subst i
    simp [Matrix.mul_apply,panel]
  · have h : (i.val < r.val + 1) ↔ i.val < r.val := by omega
    simp only [if_neg he,Matrix.mul_apply,panel,Matrix.of_apply,h]

end FlatnessBits.Forward
