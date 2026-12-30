/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPrinted
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSingleChange
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemReader

/-! Remark 9.9 on the original displacement input. Both the change
matrix and its inverse are computed; the checks of their properties
occur in the proof. The returned subtotal excludes host operations. -/
namespace FlatnessBits.WordEllipsoid
open Conforti96 Columns FlatnessGeometry
variable {n : ℕ} (C : Shape n) (a : Fin n → ℚ)

def solve (B : RationalBasis n) (b : Fin n → ℚ) : Option (Bits × ℕ) := do
  let (V,_,t) ← WordPrinted.run B
  let (z,u) ← WordSingleChange.run B.basisMatrix b V
  return (z,t+u)

theorem output_size (U V : Change n) {z : Bits} {t : ℕ}
    (h : WordPostBits.run C a U V = some (z, t)) : z.length < t := by
  obtain ⟨_,hp⟩ := WordPost.certified
  obtain ⟨r,hr,_⟩ := hp C a U V
  obtain ⟨u,hu,hl,_⟩ := SignedVectorWriter.certified (FromReduction.solve C a U V)
  have he : encodeAnswer (FromReduction.solve C a U V) = z ∧ r+u = t := by
    simpa [WordPostBits.run,hr,hu] using h
  rw [← he.1,← he.2]
  omega

theorem solve_spec (B : RationalBasis n) (b : Fin n → ℚ) :
    ∃ (c : FromReduction.Cert (E B.basisMatrix b)) (t : ℕ),
      solve B b = some (encodeSharp c,t) ∧
      WordPrinted.cost B + (encodeSharp c).length < t := by
  obtain ⟨V,s,ht,_,ha⟩ := WordPrinted.certified B
  obtain ⟨_,hp⟩ := WordSingleChange.correct n
  obtain ⟨u,hu,_⟩ := hp _ b V ha
  obtain ⟨hd,hv,hb⟩ := (Checked.admissible_iff _ _).mp ha
  obtain ⟨c,hc⟩ := FromReduction.solve_correct _ b _ V hd
    (Matrix.nonsing_inv_mul _ hv) (Matrix.mul_nonsing_inv _ hv) hb
  rw [hc] at hu
  refine ⟨c,WordPrinted.cost B+u,by simp [solve,ht,hu],?_⟩
  obtain ⟨_,hw⟩ := WordPostBits.certified
  obtain ⟨v,hv',_⟩ := hw _ b _ V hd (Matrix.nonsing_inv_mul _ hv) (Matrix.mul_nonsing_inv _ hv) hb
  rw [hc] at hv'
  have len := output_size _ _ _ _ hv'
  have e : WordUnimodularInverse.run V = some (V⁻¹,WordShapeInverse.cost
      (WordUnimodularInverse.cast V)) := WordUnimodularInverse.execution V hv
  have hsum : WordShapeInverse.cost (WordUnimodularInverse.cast V) + v = u := by
    simpa [WordSingleChange.run,e,hv'] using hu
  omega

def regular : Bool × ℕ :=
  (DetSign.test (DetExpr.expr C)).get (by rw [DetSign.execution]; rfl)

theorem regular_spec : regular C = (decide (C.det ≠ 0),DetSign.subtotal (DetExpr.expr C)) := by
  apply Option.get_of_eq_some
  rw [DetSign.execution,DetExpr.expr_val]

theorem unit (h : (regular C).1 = true) : IsUnit C.det := by
  rw [regular_spec] at h
  exact isUnit_iff_ne_zero.mpr (of_decide_eq_true h)

def run : Option (Bits × ℕ) :=
  let test := regular C
  if h : test.1 = true then do
    let (z,t) ← solve ⟨C,unit C h⟩ a
    return (z,test.2+t)
  else none

theorem certified (hc : IsUnit C.det) :
    ∃ (c : FromReduction.Cert (E C a)) (t : ℕ), run C a = some (encodeSharp c,t) ∧
      (encodeSharp c).length < t := by
  have h : (regular C).1 = true := by simp [regular_spec,isUnit_iff_ne_zero.mp hc]
  obtain ⟨c,t,ht,hs⟩ := solve_spec ⟨C,hc⟩ a
  refine ⟨c,(regular C).2+t,?_,by omega⟩
  rw [run,dif_pos h,ht]
  rfl

theorem singular (hc : C.det = 0) : run C a = none := by
  have h : (regular C).1 ≠ true := by simp [regular_spec,hc]
  rw [run,dif_neg h]

def image : Option (Bits × ℕ) := do
  let (D,t) ← WordShapeInverse.run C
  let (z,u) ← run D a
  return (z,t+u)

theorem image_spec (hc : IsUnit C.det) :
    ∃ (c : FromReduction.Cert (rational_ellipsoid C a)) (t : ℕ),
      image C a = some (encodeSharp c,t) ∧ (encodeSharp c).length < t := by
  rw [image_eq_E_inv hc]
  obtain ⟨c,t,ht,hs⟩ := certified C⁻¹ a (Matrix.isUnit_nonsing_inv_det C hc)
  exact ⟨c,WordShapeInverse.cost C+t,by
    simp [image,WordShapeInverse.execution C hc,Checked.inverse_q C hc,ht],by omega⟩

end FlatnessBits.WordEllipsoid
