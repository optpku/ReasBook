/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.PointTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.RoundPoint
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.RowWidth
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Columns
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Algorithm

/-! Remark 9.9, pp. 360–361. Correctness of the operations after Theorem 9.6.
The inverse changes of coordinates are explicit data. The existence result
does not turn the reduction path into a bit program. -/
open scoped Matrix
open FlatnessSupport FlatnessGeometry

namespace FlatnessBits.FromReduction
open Columns
variable {n : ℕ}

abbrev Cert (P : Set (Fin n → ℝ)) :=
  Sum (IntegralPointCertificate P) (EllipsoidFlatDirectionCertificate P)

def solve (C : Shape n) (a : Fin n → ℚ) (U V : ZMatrix n) :
    Sum (Fin n → ℤ) (Fin n → ℤ) :=
  let z := RoundPoint.point a U V
  if PointTest.check C a z then .inl z else
    match longest (change C V) with
    | none => .inl z
    | some i => .inr (U i)

theorem solve_correct (C : Shape n) (a : Fin n → ℚ) (U V : ZMatrix n)
    (hC : IsUnit C.det) (hUV : U * V = 1) (hVU : V * U = 1)
    (hp : ProductBound (change C V)) :
    ∃ c : Cert (E C a), encodeAnswer (solve C a U V) = encodeSharp c := by
  unfold solve
  dsimp only
  split
  · rename_i h
    exact ⟨.inl ⟨_, (PointTest.check_iff _ _ _).mp h⟩, rfl⟩
  · rename_i h
    have hx := mt (PointTest.check_iff C a (RoundPoint.point a U V)).mpr h
    have hv : IsUnit V.det := by
      exact ⟨⟨V.det,U.det,by rw [← Matrix.det_mul, hVU, Matrix.det_one],
        by rw [← Matrix.det_mul, hUV, Matrix.det_one]⟩,rfl⟩
    have hl : 2 < ∑ j, len (change C V) j := RoundPoint.long C a U V hVU hx
    obtain ⟨i,hi,hd⟩ := longest_dual (change C V) (changed_unit ⟨C,hC⟩ V hv) hp hl
    rw [hi]
    have hw : directional_width (E C a) (U i) ≤ ellipsoid_flatness_bound n := by
      rw [RowWidth.width C a U V hC hUV hVU i]
      exact hd
    exact ⟨.inr ⟨⟨_,RowWidth.row_ne_zero U V hUV i,
      hw.trans (ellipsoidFlatnessBound_le_flatDirectionBound n)⟩,hw⟩,rfl⟩

/-- For a given shape, the same reduction works at every rational center. -/
theorem all_centers (B : RationalBasis n) :
    ∃ W s V U, ∃ (hw : IsUnit (Matrix.det (W : ZMatrix n)))
        (hv : IsUnit (Matrix.det (V : ZMatrix n))),
      Conforti96.Path B 1 W s ∧ s < 3*(((n+(n+4*B.encodingSize))*n)*n+1) ∧
      InnerProductSpace.gramSchmidtBasis (B.basisAfterUnimodular W hw) =
        InnerProductSpace.gramSchmidtBasis (B.basisAfterUnimodular V hv) ∧
      FlatnessTransference.PrintedReduced (B.basisAfterUnimodular V hv) ∧
      U * V = 1 ∧ V * U = 1 ∧ ProductBound (change B.basisMatrix V) ∧
      ∀ a, ∃ c : Cert (E B.basisMatrix a),
        encodeAnswer (solve B.basisMatrix a U V) = encodeSharp c := by
  obtain ⟨W,s,V,hw,hv,path,hs,hgs,small,stable,_⟩ := Conforti96.bounded_reduction B
  have hr : FlatnessTransference.PrintedReduced (B.basisAfterUnimodular V hv) :=
    ⟨small,stable⟩
  have hp := of_printed B V hv hr
  have hUV := Matrix.nonsing_inv_mul V hv
  have hVU := Matrix.mul_nonsing_inv V hv
  refine ⟨W,s,V,V⁻¹,hw,hv,path,hs,hgs,hr,hUV,hVU,hp,fun a ↦ ?_⟩
  exact solve_correct _ a _ _ B.2 hUV hVU hp

theorem image_all_centers (C : Shape n) (hC : IsUnit C.det) :
    ∃ D : Shape n, ∃ U V : ZMatrix n, C * D = 1 ∧ D * C = 1 ∧ U * V = 1 ∧ V * U = 1 ∧
      ProductBound (change D V) ∧ ∀ a, ∃ c : Cert (rational_ellipsoid C a),
        encodeAnswer (solve D a U V) = encodeSharp c := by
  obtain ⟨_,_,V,U,_,_,_,_,_,_,hu,hv,hp,hs⟩ :=
    all_centers (⟨C⁻¹,Matrix.isUnit_nonsing_inv_det C hC⟩ : RationalBasis n)
  refine ⟨C⁻¹,U,V,Matrix.mul_nonsing_inv C hC,Matrix.nonsing_inv_mul C hC,hu,hv,hp,fun a ↦ ?_⟩
  rw [image_eq_E_inv hC]
  exact hs a

/-- Transport to Theorem 9.7(2). The output bits are identical, for every
set between the two ellipsoids, including the polytope in the statement. -/
theorem sandwich (C : Shape n) (a : Fin n → ℚ) (U V : ZMatrix n)
    (hC : IsUnit C.det) (hUV : U * V = 1) (hVU : V * U = 1)
    (hp : ProductBound (change (innerMatrix C) V)) {P : Set (Fin n → ℝ)}
    (hin : E (innerMatrix C) a ⊆ P) (hout : P ⊆ E C a) :
    ∃ c : Sum (IntegralPointCertificate P) (FlatDirectionCertificate P),
      encodeAnswer (solve (innerMatrix C) a U V) = encodeCertificate c := by
  obtain ⟨d,hd⟩ := solve_correct _ a U V (innerMatrix_nonsingular hC) hUV hVU hp
  refine ⟨liftCertificate hC hin hout d, ?_⟩
  rw [encodeCertificate, liftCertificate_preserves_data]
  exact hd

theorem all_sandwiches (C : Shape n) (hC : IsUnit C.det) :
    ∃ U V : ZMatrix n, U * V = 1 ∧ V * U = 1 ∧ ProductBound (change (innerMatrix C) V) ∧
      ∀ (a : Fin n → ℚ) (P : Set (Fin n → ℝ)), E (innerMatrix C) a ⊆ P → P ⊆ E C a →
        ∃ c : Sum (IntegralPointCertificate P) (FlatDirectionCertificate P),
          encodeAnswer (solve (innerMatrix C) a U V) = encodeCertificate c := by
  obtain ⟨_,_,V,U,_,_,_,_,_,_,hu,hv,hp,_⟩ :=
    all_centers (⟨innerMatrix C,innerMatrix_nonsingular hC⟩ : RationalBasis n)
  exact ⟨U,V,hu,hv,hp,fun a _ hin hout ↦ sandwich C a U V hC hu hv hp hin hout⟩

end FlatnessBits.FromReduction
