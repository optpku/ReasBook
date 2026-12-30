/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardNormal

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

variable (B X : Shape n) (r : Fin n)

theorem pivot_ne (h : panel B r.val * X = 1)
    (hu : IsUnit (panel B (r.val+1)).det) : (B * X) r r ≠ 0 := by
  intro he
  have hz (i : Fin n) : (panel B (r.val+1) * X) i r = 0 := by
    rw [panel_mul,h]
    by_cases hi : i = r
    · subst i; exact (if_pos rfl).trans he
    · simp [hi,Matrix.one_apply]
  have hx (i : Fin n) : X i r = 0 := by
    have hc : ((panel B (r.val+1))⁻¹ * (panel B (r.val+1) * X)) i r = 0 := by
      rw [Matrix.mul_apply]
      simp [hz]
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at hc
  have hh := congrArg (fun Y : Shape n => Y r r) h
  simp [Matrix.mul_apply,hx] at hh

/-- One step of ordinary elimination on the augmented system. -/
def pivot : Shape n :=
  Matrix.of fun i j => X i j - X i r *
    (((B * X) r j - (1 : Shape n) r j) / (B * X) r r)

theorem pivot_mul (T : Shape n) (i j : Fin n) :
    (T * pivot B X r) i j = (T * X) i j -
      (T * X) i r * (((B * X) r j - (1 : Shape n) r j) / (B * X) r r) := by
  simp only [Matrix.mul_apply,pivot,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_mul, mul_assoc]

theorem pivot_next (h : panel B r.val * X = 1)
    (hu : IsUnit (panel B (r.val+1)).det) :
    pivot B X r = (panel B (r.val+1))⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [pivot_mul,panel_mul,panel_mul,h]
  by_cases hi : i = r
  · subst i
    rw [if_pos rfl,if_pos rfl,mul_div_cancel₀ _ (pivot_ne B X r h hu)]
    abel
  · simp [hi,Matrix.one_apply]

end FlatnessBits.Forward
