/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexList
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMean

/-! The mean of all valid active-row intersections lies in the interior
of a compact polyhedron with nonempty interior, even with repetitions. -/
namespace FlatnessBits.VertexMean
open scoped Matrix
open Filter Topology

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def center := WordMean.mean (VertexList.points A b)

private theorem row_mean (xs : List (Fin n → ℚ)) (i : Fin m) :
    (A *ᵥ WordMean.mean xs) i =
      (xs.map fun x ↦ (A *ᵥ x) i).sum / (xs.length : ℚ) := by
  let total (ys : List (Fin n → ℚ)) := fun j ↦ (ys.map fun x ↦ x j).sum
  have ht : (A *ᵥ total xs) i = (xs.map fun x ↦ (A *ᵥ x) i).sum := by
    induction xs with
    | nil => simp [total, Matrix.mulVec, dotProduct]
    | cons x xs ih =>
      have e : total (x :: xs) = x + total xs := by ext; simp [total]
      rw [e, Matrix.mulVec_add, Pi.add_apply, ih, List.map_cons, List.sum_cons]
  have he : WordMean.mean xs = (xs.length : ℚ)⁻¹ • total xs := by
    ext j
    simp only [WordMean.mean, total, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he, Matrix.mulVec_smul, Pi.smul_apply, ht, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem sum_bound {α : Type} (xs : List α) (f : α → ℚ) (c : ℚ)
    (hf : ∀ x ∈ xs, f x ≤ c) :
    (xs.map f).sum ≤ c * xs.length ∧
      ((∃ x ∈ xs, f x < c) → (xs.map f).sum < c * xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hle,hlt⟩ := ih (fun z hz ↦ hf z (List.mem_cons_of_mem _ hz))
    have hx := hf x List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_comm (_ * _)]
    refine ⟨add_le_add hx hle, ?_⟩
    rintro ⟨z,hz,hz'⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact add_lt_add_of_lt_of_le hz' hle
    · exact add_lt_add_of_le_of_lt hx (hlt ⟨z,hz,hz'⟩)

private theorem row_le (i : Fin m) (x : Fin n → ℚ) (hx : x ∈ VertexList.points A b) :
    (A *ᵥ x) i ≤ b i := by
  have h := (VertexTest.feasible_iff A b x).mpr (VertexList.mem A b x hx)
  rw [VertexTest.feasible, decide_eq_true_eq] at h
  exact h i

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
  (hk : IsCompact (rational_matrix_polyhedron A b))

include hi hk
private theorem count_pos : (0 : ℚ) < (VertexList.points A b).length := by
  exact_mod_cast List.length_pos_iff.mpr
    (VertexList.nonempty A b (hi.mono interior_subset) hk)

theorem feasible : ∀ i, (A *ᵥ center A b) i ≤ b i := by
  intro i
  rw [center, row_mean, div_le_iff₀ (count_pos A b hi hk)]
  exact (sum_bound _ _ _ (row_le A b i)).1

theorem strict (i : Fin m) (h : A i ≠ 0) : (A *ᵥ center A b) i < b i := by
  rw [center, row_mean, div_lt_iff₀ (count_pos A b hi hk)]
  exact (sum_bound _ _ _ (row_le A b i)).2 (VertexList.strict A b hi hk i h)

theorem interior_mem :
    VertexTest.realVec (center A b) ∈ interior (rational_matrix_polyhedron A b) := by
  let B := A.map (Rat.castHom ℝ)
  let z := VertexTest.realVec (center A b)
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ x in 𝓝 z, ∀ i, (B *ᵥ x) i ≤ (b i : ℝ)
  apply eventually_all.mpr
  intro i
  by_cases h : A i = 0
  · have hb : 0 ≤ b i := by simpa [Matrix.mulVec, h] using feasible A b hi hk i
    exact Eventually.of_forall fun x ↦ by
      have he : B i = 0 := by ext j; simp [B,h]
      simp [Matrix.mulVec, he, hb]
  · have he : (B *ᵥ z) i = ((A *ᵥ center A b) i : ℝ) := by
      simp [B,z,VertexTest.realVec,Matrix.mulVec,dotProduct]
    have hlt : (B *ᵥ z) i < (b i : ℝ) := he.trans_lt (by exact_mod_cast strict A b hi hk i h)
    have hf : Continuous fun x : Fin n → ℝ ↦ (B *ᵥ x) i :=
      (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    exact (hf.continuousAt.eventually (gt_mem_nhds hlt)).mono (fun _ h' ↦ le_of_lt h')

end FlatnessBits.VertexMean
