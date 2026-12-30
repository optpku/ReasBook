/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardIterate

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

open RowDigit (combine)
open Polynomial AxisCost FlatnessGeometry
attribute [local irreducible] multiply eliminate trans

def normal := (combine trans copyBits).seq multiply
def convertShape := (combine (normal.seq eliminate) trans).seq multiply

variable (A : Shape n) (x : Fin n → ℚ)

theorem normal_ok : normal.Emits (system A x) (system (Aᵀ * A) x) :=
  chain (concat (chain (trans_ok A x) (framed _)) (copy_spec _)) (multiply_ok Aᵀ x A)

theorem convert_ok (ha : IsUnit A.det) :
    convertShape.Emits (system A x) (system A⁻¹ x) := by
  have hu := panel_unit A ha n
  rw [panel_full] at hu
  have he : A⁻¹ = (Aᵀ * A)⁻¹ * Aᵀ :=
    Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu])
  have h := chain (normal_ok A x) (eliminate_ok _ x (panel_unit A ha))
  rw [he]
  exact chain (concat (chain h (framed _)) (trans_ok A x)) (multiply_ok _ _ _)

attribute [local irreducible] convertShape

theorem roundtrip (ha : IsUnit A.det) :
    (convertShape.seq convertShape).Emits (system A x) (system A x) := by
  have h := convert_ok A⁻¹ x (Matrix.isUnit_nonsing_inv_det A ha)
  rw [Matrix.nonsing_inv_nonsing_inv A ha] at h
  exact chain (convert_ok A x ha) h

/-- Conversion in either direction, charged in the original representation. -/
theorem measured_conversion : ∃ p : Polynomial ℕ, ∀ {d : ℕ}
    (M : Shape d) (a : Fin d → ℚ), IsUnit M.det →
    ∃ t, Trace convertShape (system M a) (system M⁻¹ a) t ∧
      rational_ellipsoid M a = E M⁻¹ a ∧ E M a = rational_ellipsoid M⁻¹ a ∧
      (system M a).length + t + (system M⁻¹ a).length ≤
        p.eval (rational_linear_system_encoding_size M a) := by
  obtain ⟨p,hp⟩ := convertShape.polynomial
  refine ⟨(X + p + p).comp (7*X+2),?_⟩
  intro d M a hm
  obtain ⟨t,ht,hb⟩ := exact_steps (convert_ok M a hm)
  refine ⟨t,ht,image_eq_E_inv hm,E_eq_image_inv hm,?_⟩
  have he (l : ℕ) : (7*X+2 : Polynomial ℕ).eval l = 7*l+2 := by simp
  rw [eval_comp,he]
  apply le_trans _ (evalMono (X+p+p) (shape_length M a))
  rw [eval_add,eval_add,eval_X,hp]
  have hs := ht.2.1
  omega

end FlatnessBits.Forward.Elim
