/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePick
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnitSimplex
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AffinePullback

/-! A shape-independent inner ball and outer box in vertex coordinates.
Both balls use the product norm, not the Euclidean norm of the ellipsoid test. -/
namespace FlatnessBits.FrameBody
open FrameDet VertexTest UnitSimplex
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (u : Point n) (z : Frame n)

noncomputable def coords (x : Fin n → ℝ) :=
  (Checked.shapeInverse (matrix u z)).map (Rat.castHom ℝ) *ᵥ (x-realVec u)

theorem mapped (hd : IsUnit (matrix u z).det) (x : Fin n → ℝ) :
    coords u z (AffinePullback.map u (matrix u z) x) = x := by
  rw [coords, AffinePullback.map, add_sub_cancel_left, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, Checked.inverse_q _ hd, Matrix.nonsing_inv_mul _ hd,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem vertex_box (hz : FramePick.Maximal u (VertexList.points A b) z)
    (hd : IsUnit (matrix u z).det) (y : Point n) (hy : y ∈ VertexList.points A b) :
    coords u z (realVec y) ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs]
  have he : coords u z (realVec y) j =
      ((Checked.shapeInverse (matrix u z) *ᵥ (y - u)) j : ℝ) := by
    simp [coords, realVec, Matrix.mulVec, dotProduct]
  rw [he, ← Rat.cast_abs]
  exact_mod_cast FramePick.coordinate u hz hd y hy j

theorem outer (hc : IsCompact (rational_matrix_polyhedron A b))
    (hz : FramePick.Maximal u (VertexList.points A b) z)
    (hd : IsUnit (matrix u z).det) :
    rational_matrix_polyhedron (A * matrix u z) (b - A *ᵥ u) ⊆ Metric.closedBall 0 1 := by
  let H := coords u z ⁻¹' Metric.closedBall 0 1
  have he : Set.extremePoints ℝ (rational_matrix_polyhedron A b) ⊆ H := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := VertexList.covers A b x hx
    exact vertex_box A b u z hz hd y hy
  have hv : Convex ℝ H := by
    intro x hx y hy r s hr hs hrs
    have e : r • x + s • y - realVec u = r • (x-realVec u) + s • (y-realVec u) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hrs, one_smul]
    change coords u z (r • x + s • y) ∈ Metric.closedBall 0 1
    rw [coords, e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact convex_closedBall (0 : Fin n → ℝ) 1 (x := coords u z x) (y := coords u z y)
      hx hy hr hs hrs
  have ht : Continuous (coords u z) :=
    Continuous.matrix_mulVec continuous_const (continuous_id.sub continuous_const)
  have hsub : rational_matrix_polyhedron A b ⊆ H := by
    rw [← closure_convexHull_extremePoints hc (OuterGeometry.convex_polyhedron A b)]
    exact closure_minimal (convexHull_min he hv) (Metric.isClosed_closedBall.preimage ht)
  rw [← AffinePullback.polyhedron]
  intro x hx
  simpa only [H, Set.mem_preimage, mapped u z hd] using hsub hx

theorem inner (hu : u ∈ VertexList.points A b)
    (hz : From (VertexList.points A b) z) :
    Metric.closedBall (fun _ : Fin n ↦ radius n) (radius n) ⊆
      rational_matrix_polyhedron (A * matrix u z) (b - A *ᵥ u) := by
  apply closedBall_subset (OuterGeometry.convex_polyhedron _ _)
  · rw [← AffinePullback.polyhedron, Set.mem_preimage, AffinePullback.map,
      Matrix.mulVec_zero, add_zero]
    exact VertexList.mem A b u hu
  · intro i
    rw [← AffinePullback.polyhedron, Set.mem_preimage]
    have he : AffinePullback.map u (matrix u z) (Pi.single i 1) = realVec (z i) := by
      ext j
      simp [AffinePullback.map, matrix, realVec]
    rw [he]
    exact VertexList.mem A b _ (hz i)

def Normal (P : Set (Fin n → ℝ)) : Prop :=
  Metric.closedBall (fun _ : Fin n ↦ radius n) (radius n) ⊆ P ∧
    P ⊆ Metric.closedBall 0 1

theorem normalize (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (hu : u ∈ VertexList.points A b)
    (hz : FramePick.Maximal u (VertexList.points A b) z) :
    IsUnit (matrix u z).det ∧
      Normal (rational_matrix_polyhedron (A * matrix u z) (b - A *ᵥ u)) := by
  have hd := FramePick.nonsingular u A b hi hc hz
  exact ⟨hd, inner A b u z hu hz.1, outer A b u z hc hz hd⟩

end FlatnessBits.FrameBody
