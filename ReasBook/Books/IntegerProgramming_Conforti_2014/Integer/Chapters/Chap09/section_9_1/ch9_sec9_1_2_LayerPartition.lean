/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedLayer

/-! Exercise 9.10. The admissible levels partition all integral points.
The inverse coordinates below are used only to prove uniqueness. -/
namespace FlatnessBits.LayerPartition
open BranchSearch
open scoped Matrix
variable {m n : ℕ}
variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def image (j : ℤ) :=
  restore c.D (c.origin j) '' points (c.childA A) (c.childb A b j)

theorem restore_mem (j : ℤ) (y : Fin n → ℤ) (hy : y ∈ points (c.childA A) (c.childb A b j)) :
    restore c.D (c.origin j) y ∈ points A b :=
  (tailColumnsPolyhedronMembership_iff A b c.D (c.origin j) y).2 hy

theorem image_eq (hc : c.Valid A b) {j : ℤ} (hj : coefficientGcd c.d ∣ j) :
    image c A b j = points A b ∩ {z | c.d ⬝ᵥ z = j} := by
  rw [c.param A b hc j hj]
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨restore_mem c A b j y hy, y, rfl⟩
  · rintro _ ⟨hz, y, rfl⟩
    exact ⟨y, (tailColumnsPolyhedronMembership_iff A b c.D (c.origin j) y).1 hz, rfl⟩

theorem index_mem (hc : c.Valid A b) {z : Fin (n + 1) → ℤ} (hz : z ∈ points A b) :
    c.d ⬝ᵥ z ∈ c.levels.filter (fun k ↦ decide (coefficientGcd c.d ∣ k)) := by
  refine List.mem_filter.mpr ⟨Levels.covers hc.2.2.2 z hz, decide_eq_true ?_⟩
  exact (intDot_exists_iff_dvd_coefficientGcd c.d _).mp ⟨z, rfl⟩

theorem exact (hc : c.Valid A b) :
    (⋃ j ∈ c.levels.filter (fun k ↦ decide (coefficientGcd c.d ∣ k)), image c A b j) =
      points A b := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, _, y, hy, rfl⟩
    exact restore_mem c A b j y hy
  · intro hz
    have hj := index_mem c A b hc hz
    refine ⟨_, hj, ?_⟩
    rw [image_eq c A b hc (of_decide_eq_true (List.mem_filter.mp hj).2)]
    exact ⟨hz, rfl⟩

theorem disjoint (hc : c.Valid A b) {j k : ℤ}
    (hj : coefficientGcd c.d ∣ j) (hk : coefficientGcd c.d ∣ k) (h : j ≠ k) :
    Disjoint (image c A b j) (image c A b k) := by
  rw [image_eq c A b hc hj, image_eq c A b hc hk]
  exact Set.disjoint_left.mpr fun z hz hw ↦ h (Eq.trans (Eq.symm hz.2) hw.2)

theorem injective (hc : c.Valid A b) (j : ℤ) :
    Function.Injective (restore c.D (c.origin j)) := by
  have he : (c.T⁻¹).submatrix Fin.succ id * c.D = 1 := by
    rw [Cut.D, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.nonsing_inv_mul c.T hc.2.1, Matrix.submatrix_one _ (Fin.succ_injective n)]
  intro y v hy
  have h : c.D *ᵥ y = c.D *ᵥ v := add_left_cancel hy
  have hu := congrArg (fun z ↦ (c.T⁻¹).submatrix Fin.succ id *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, he, Matrix.one_mulVec] using hu

theorem unique (hc : c.Valid A b) {z : Fin (n + 1) → ℤ} (hz : z ∈ points A b) :
    ∃! q : ℤ × (Fin n → ℤ),
      q.1 ∈ c.levels.filter (fun k ↦ decide (coefficientGcd c.d ∣ k)) ∧
      q.2 ∈ points (c.childA A) (c.childb A b q.1) ∧
      restore c.D (c.origin q.1) q.2 = z := by
  have hj := index_mem c A b hc hz
  have h : z ∈ image c A b (c.d ⬝ᵥ z) := by
    rw [image_eq c A b hc (of_decide_eq_true (List.mem_filter.mp hj).2)]
    exact ⟨hz, rfl⟩
  obtain ⟨y, hy, he⟩ := h
  refine ⟨(c.d ⬝ᵥ z, y), ⟨hj, hy, he⟩, ?_⟩
  rintro ⟨k, v⟩ ⟨hk, hv, hvz⟩
  have hm : z ∈ image c A b k := ⟨v, hv, hvz⟩
  rw [image_eq c A b hc (of_decide_eq_true (List.mem_filter.mp hk).2)] at hm
  have e : c.d ⬝ᵥ z = k := hm.2
  subst k
  exact Prod.ext rfl (injective c A b hc _ (Eq.trans hvz he.symm))

end FlatnessBits.LayerPartition
