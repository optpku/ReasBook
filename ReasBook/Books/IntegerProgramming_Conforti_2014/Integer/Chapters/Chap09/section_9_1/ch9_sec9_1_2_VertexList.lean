/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ActiveRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DomainTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OuterGeometry
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RowGraph

/-! Rational points obtained from nonsingular active row tuples.
Repetitions are allowed. For compact polyhedra with interior, every nonzero
row has a strictly feasible entry in the list. -/
namespace FlatnessBits.VertexList
open scoped Matrix
open VertexTest

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def valid (r : Fin n → Fin m) : Bool :=
  decide ((A.submatrix r id).det ≠ 0) && feasible A b (candidate A b r)

def points : List (Fin n → ℚ) :=
  ((tuples m n).filter (valid A b)).map (candidate A b)

theorem mem (x : Fin n → ℚ) (h : x ∈ points A b) :
    realVec x ∈ rational_matrix_polyhedron A b := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  exact (feasible_iff A b _).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2).2

theorem covers (x : Fin n → ℝ) (hx : x ∈ Set.extremePoints ℝ (rational_matrix_polyhedron A b)) :
    ∃ y ∈ points A b, realVec y = x := by
  obtain ⟨r,hu,hr⟩ := ActiveRows.select A b hx
  have he := recover A b r hu hr
  refine ⟨candidate A b r, List.mem_map.mpr ⟨r, ?_, rfl⟩, he⟩
  refine List.mem_filter.mpr ⟨tuples_mem r, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · exact decide_eq_true hu.ne_zero
  · rw [feasible_iff, he]
    exact hx.1

theorem nonempty (hne : (rational_matrix_polyhedron A b).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) : points A b ≠ [] := by
  obtain ⟨x, hx⟩ := hc.extremePoints_nonempty hne
  obtain ⟨y, hy, _⟩ := covers A b x hx
  exact List.ne_nil_of_mem hy

theorem strict (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (i : Fin m) (hne : A i ≠ 0) :
    ∃ y ∈ points A b, (A *ᵥ y) i < b i := by
  by_contra! h
  let B := A.map (Rat.castHom ℝ)
  let H : Set (Fin n → ℝ) := {x | (B *ᵥ x) i = (b i : ℝ)}
  have he : Set.extremePoints ℝ (rational_matrix_polyhedron A b) ⊆ H := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := covers A b x hx
    have hf := (feasible_iff A b y).mpr (mem A b y hy)
    rw [feasible, decide_eq_true_eq] at hf
    have eq := le_antisymm (hf i) (h y hy)
    change (B *ᵥ realVec y) i = (b i : ℝ)
    rw [← eq]
    simp [B, Matrix.mulVec, realVec, dotProduct]
  have hconv : Convex ℝ H := by
    intro x hx y hy r t _ _ hrt
    change (B *ᵥ x) i = (b i : ℝ) at hx
    change (B *ᵥ y) i = (b i : ℝ) at hy
    change (B *ᵥ (r • x + t • y)) i = (b i : ℝ)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, hx, hy, ← add_smul, hrt, one_smul]
  have hclosed : IsClosed H := by
    have hf : Continuous fun x : Fin n → ℝ ↦ (B *ᵥ x) i :=
      (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    exact isClosed_eq hf continuous_const
  have hall : rational_matrix_polyhedron A b ⊆ H := by
    rw [← closure_convexHull_extremePoints hc (OuterGeometry.convex_polyhedron A b)]
    exact closure_minimal (convexHull_min he hconv) hclosed
  apply hne
  apply (RowGraph.zero_iff _).mpr
  apply DomainTest.constant_zero hi _ (c := (rational_vector_common_denominator (A i) : ℝ) * b i)
  intro x hx
  have hdot : (fun j ↦ (A i j : ℝ)) ⬝ᵥ x = (b i : ℝ) := hall hx
  change (fun j ↦ (common_denominator_scaled_vector (A i) j : ℝ)) ⬝ᵥ x = _
  rw [common_denominator_scaled_vector_eq_smul_real, smul_dotProduct, hdot, smul_eq_mul]

end FlatnessBits.VertexList
