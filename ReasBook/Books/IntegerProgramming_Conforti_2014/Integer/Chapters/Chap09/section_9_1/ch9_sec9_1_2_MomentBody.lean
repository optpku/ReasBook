/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentWeights

namespace FlatnessBits.Moment
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem real_data (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ (D : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (w : Fin m → ℝ),
      let R := A.map (Rat.castHom ℝ)
      let s := (fun i => (b i : ℝ)) - R *ᵥ a
      IsUnit D.det ∧ (∀ i, euclideanNorm ((R * D) i) ≤ s i) ∧
      (∀ i, 0 ≤ w i) ∧ mass s w = n ∧ residue (R * D) s w = 0 := by
  let K := rationalMatrixPolyhedronConvexBody A b hi hc
  let R := A.map (Rat.castHom ℝ)
  obtain ⟨D,a,hd,hin,hmax⟩ := existsDetMaximalDirectAffineEuclideanBall K hi
  let s := (fun i => (b i : ℝ)) - R *ᵥ a
  have hL (x : Fin n → ℝ) : x ∈ normalizedBody K D a ↔ (R * D) *ᵥ x ≤ s := by
    change a + D *ᵥ x ∈ rational_matrix_polyhedron A b ↔ _
    rw [mem_rational_matrix_polyhedron,Matrix.mulVec_add,Matrix.mulVec_mulVec]
    unfold s R
    rw [le_sub_iff_add_le,add_comm]
  obtain ⟨hunit,hdet⟩ := normalizedBody_unitBall_subset_and_detMaximal K D a hd hin hmax
  have hu := row_norm (R * D) s (fun y hy => (hL y).mp (hunit hy))
  obtain ⟨w,hw,hm,hr⟩ := weights (R * D) s hu (normalizedBody K D a) hL
    (fun hn => normalizedContactMomentTarget_mem_convexHull_of_normalizedDetMaximal
      _ hn (isCompact_normalizedBody K D a hd) (convex_normalizedBody K D a) hunit hdet)
  exact ⟨D,a,w,hd,hu,hw,hm,hr⟩

end FlatnessBits.Moment
