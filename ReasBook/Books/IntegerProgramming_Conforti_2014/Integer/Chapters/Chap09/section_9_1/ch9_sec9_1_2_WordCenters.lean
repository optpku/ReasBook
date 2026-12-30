/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPostBits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordShapeInverse

/-! The same change works for every center. Existence comes from the
original proof of Theorem 9.6. The word program takes both matrices as
inputs and charges the postprocessing, not their construction. -/
namespace FlatnessBits.WordCenters
open FlatnessGeometry FlatnessSupport Columns Polynomial

theorem displacement : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (C : Shape n), IsUnit C.det →
    ∃ U V : ZMatrix n, U * V = 1 ∧ V * U = 1 ∧ ProductBound (change C V) ∧
      ∀ a : Fin n → ℚ, ∃ (c : FromReduction.Cert (E C a)) (t : ℕ),
        WordPostBits.run C a U V = some (encodeSharp c,t) ∧
        t ≤ p.eval (rational_linear_system_encoding_size C a) := by
  obtain ⟨p,hp⟩ := WordPostBits.certified
  refine ⟨p, ?_⟩
  intro n C hc
  obtain ⟨_,_,V,U,_,_,_,_,_,_,hu,hv,hb,hs⟩ :=
    FromReduction.all_centers (⟨C,hc⟩ : RationalBasis n)
  refine ⟨U,V,hu,hv,hb,fun a ↦ ?_⟩
  obtain ⟨c,hc'⟩ := hs a
  obtain ⟨t,ht,ht'⟩ := hp C a U V hc hu hv hb
  refine ⟨c,t,?_,ht'⟩
  rw [← hc']
  exact ht

def image {n : ℕ} (C : Shape n) (a : Fin n → ℚ) (U V : ZMatrix n) : Option (Bits × ℕ) := do
  let (D,t) ← WordShapeInverse.run C
  let (w,u) ← WordPostBits.run D a U V
  return (w,t+u)

theorem image_centers (n : ℕ) : ∃ p : Polynomial ℕ, ∀ C : Shape n, IsUnit C.det →
    ∃ U V : ZMatrix n, U * V = 1 ∧ V * U = 1 ∧ ProductBound (change C⁻¹ V) ∧
      ∀ a : Fin n → ℚ, ∃ (c : FromReduction.Cert (rational_ellipsoid C a)) (t : ℕ),
        image C a U V = some (encodeSharp c,t) ∧
        t ≤ p.eval (rational_linear_system_encoding_size C a) := by
  obtain ⟨p,hp⟩ := displacement
  obtain ⟨q,hq⟩ := WordShapeInverse.polynomial n
  refine ⟨q + p.comp (q+X),?_⟩
  intro C hc
  obtain ⟨U,V,hu,hv,hb,hr⟩ := hp C⁻¹ (Matrix.isUnit_nonsing_inv_det C hc)
  refine ⟨U,V,hu,hv,hb,fun a ↦ ?_⟩
  rw [image_eq_E_inv hc]
  obtain ⟨c,t,ht,ht'⟩ := hr a
  refine ⟨c,WordShapeInverse.cost C+t,?_,?_⟩
  · simp [image,WordShapeInverse.execution C hc,Checked.inverse_q C hc,ht]
  · let s := rational_linear_system_encoding_size C a
    have h := (hq C hc).trans (evalMono q (show rational_matrix_encoding_size C ≤ s from
      Nat.le_add_right _ _))
    rw [Checked.inverse_q C hc] at h
    rw [eval_add,eval_comp,eval_add,eval_X]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans h)
      (ht'.trans (evalMono p (Nat.add_le_add ((Nat.le_add_left _ _).trans h)
        (show EncodingSize.rationalVector a ≤ s from Nat.le_add_left _ _))))

end FlatnessBits.WordCenters
