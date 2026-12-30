/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ExactRounding

/-! Transport a pair of rational ellipsoids from affine coordinates. -/

namespace FlatnessBits.AffinePullback
open FlatnessGeometry VertexTest
open scoped Matrix
variable {m n : ℕ} (u : Fin n → ℚ) (B : Columns.Shape n)

noncomputable def map (x : Fin n → ℝ) : Fin n → ℝ :=
  realVec u + B.map (Rat.castHom ℝ) *ᵥ x

private theorem cast_mulVec (A : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ) :
    realVec (A *ᵥ v) = A.map (Rat.castHom ℝ) *ᵥ realVec v :=
  funext (RingHom.map_mulVec (Rat.castHom ℝ) A v)

theorem map_rational (a : Fin n → ℚ) :
    map u B (realVec a) = realVec (u + B *ᵥ a) := by
  rw [map, ← cast_mulVec]
  ext i
  simp [realVec]

theorem polyhedron (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    map u B ⁻¹' rational_matrix_polyhedron A b =
      rational_matrix_polyhedron (A * B) (b - A *ᵥ u) := by
  ext x
  rw [Set.mem_preimage, mem_rational_matrix_polyhedron, mem_rational_matrix_polyhedron,
    map, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.map_mul, ← cast_mulVec]
  change _ ≤ realVec b ↔ _ ≤ realVec (b - A *ᵥ u)
  rw [show realVec (b - A *ᵥ u) = realVec b - realVec (A *ᵥ u) by ext; simp [realVec]]
  rw [le_sub_iff_add_le, add_comm]

theorem surjective (hB : IsUnit B.det) : Function.Surjective (map u B) := by
  intro x
  refine ⟨(Checked.shapeInverse B).map (Rat.castHom ℝ) *ᵥ (x - realVec u), ?_⟩
  rw [map, Matrix.mulVec_mulVec, ← Matrix.map_mul, Checked.inverse_q B hB,
    Matrix.mul_nonsing_inv _ hB, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec, add_sub_cancel]

theorem mem_image (hB : IsUnit B.det) (C : Columns.Shape n) (a : Fin n → ℚ)
    (x : Fin n → ℝ) :
    map u B x ∈ E (C * Checked.shapeInverse B) (u + B *ᵥ a) ↔ x ∈ E C a := by
  have hd : map u B x - realVec (u + B *ᵥ a) = B.map (Rat.castHom ℝ) *ᵥ (x - realVec a) := by
    rw [← map_rational, map, map, add_sub_add_left_eq_sub, Matrix.mulVec_sub]
  rw [mem_E,mem_E]
  unfold realVec at hd
  rw [hd, Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc,
    Checked.inverse_q B hB, Matrix.nonsing_inv_mul _ hB, Matrix.mul_one]

theorem sandwich (hB : IsUnit B.det) {K : Set (Fin n → ℝ)}
    (C : Columns.Shape n) (a : Fin n → ℚ) (hC : IsUnit C.det)
    (hi : E (innerMatrix C) a ⊆ map u B ⁻¹' K)
    (ho : map u B ⁻¹' K ⊆ E C a) :
    IsUnit (C * Checked.shapeInverse B).det ∧
      E (innerMatrix (C * Checked.shapeInverse B)) (u + B *ᵥ a) ⊆ K ∧
      K ⊆ E (C * Checked.shapeInverse B) (u + B *ᵥ a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Checked.inverse_q B hB, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    exact hC.mul hB.inv
  · intro y hy
    obtain ⟨x,rfl⟩ := surjective u B hB y
    rw [innerMatrix, ← Matrix.smul_mul] at hy
    exact hi ((mem_image u B hB (innerMatrix C) a x).mp hy)
  · intro y hy
    obtain ⟨x,rfl⟩ := surjective u B hB y
    exact (mem_image u B hB C a x).mpr (ho hy)

theorem check (hB : IsUnit B.det)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Columns.Shape n) (a : Fin n → ℚ)
    (h : ExactRounding.check (A * B) (b - A *ᵥ u) C a = true) :
    ExactRounding.check A b (C * Checked.shapeInverse B) (u + B *ᵥ a) = true := by
  rw [ExactRounding.check_iff, ← polyhedron] at h
  exact (ExactRounding.check_iff _ _ _ _).mpr (sandwich u B hB C a h.1 h.2.1 h.2.2)

end FlatnessBits.AffinePullback
