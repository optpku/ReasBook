/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Order.Iterate
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_12.ch3_sec3_12_theorem_3_37.Recession
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_6.ch3_sec3_6_proposition_3_15
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_4_1.ch5_sec5_4_1_theorem_5_22
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_3.ch10_sec10_3_1_lemma_10_7

open Function
open scoped LovaszSchrijverNotation
open scoped CoordinateLiftProjectNotation

section Theorem1010

variable {n : ℕ}

private theorem homogenized_cone_mono
    {P Q : Set (Fin n → ℝ)}
    (hPQ : P ⊆ Q) :
    homogenized_cone P ⊆ homogenized_cone Q := by
  intro y hy
  rw [mem_homogenized_cone_iff] at hy ⊢
  rcases hy with ⟨t, ht, x, hx, rfl⟩
  exact ⟨t, ht, x, convexHull_mono hPQ hx, rfl⟩

private theorem isLovaszSchrijverMatrix_mono
    {P Q : Set (Fin n → ℝ)}
    (hPQ : P ⊆ Q)
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hY : IsLovaszSchrijverMatrix P Y) :
    IsLovaszSchrijverMatrix Q Y := by
  rw [isLovaszSchrijverMatrix_iff] at hY ⊢
  rcases hY with ⟨h_symm, h0, hrest, hdiag⟩
  refine ⟨h_symm, homogenized_cone_mono hPQ h0, ?_, hdiag⟩
  intro i
  rcases hrest i with ⟨hi, hdiff⟩
  exact ⟨homogenized_cone_mono hPQ hi, homogenized_cone_mono hPQ hdiff⟩

private theorem top_nonneg_of_mem_homogenized_cone
    {P : Set (Fin n → ℝ)}
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ homogenized_cone P) :
    0 ≤ y 0 := by
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hx, rfl⟩
  simpa [homogenized_point] using ht

private theorem exists_convexHull_eq_top_smul_homogenized_point_of_mem_homogenized_cone
    {P : Set (Fin n → ℝ)}
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ homogenized_cone P) :
    ∃ x : Fin n → ℝ, x ∈ convexHull ℝ P ∧ y = y 0 • homogenized_point x := by
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hxHull, rfl⟩
  refine ⟨x, hxHull, ?_⟩
  simp [homogenized_point]

private theorem homogenized_point_succ_apply
    (x : Fin n → ℝ)
    (i : Fin n) :
    homogenized_point x i.succ = x i :=
  rfl

private theorem mem_convexHull_coordinate_zero_slice
    (P : Set (Fin n → ℝ))
    (hP_subset : P ⊆ prefix_unit_box (Nat.le_refl n))
    (j : Fin n)
    {x : Fin n → ℝ}
    (hxHull : x ∈ convexHull ℝ P)
    (hxj : x j = 0) :
    x ∈ convexHull ℝ (P ∩ {y : Fin n → ℝ | y j = 0}) := by
  let πj : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hP_nonpos : P ⊆ (-πj) ⁻¹' Set.Iic (0 : ℝ) := by
    intro y hy
    have hyBox : y ∈ prefix_unit_box (Nat.le_refl n) := hP_subset hy
    have hyj_nonneg : 0 ≤ y j := (mem_prefix_unit_box_iff (Nat.le_refl n) y).1 hyBox j |>.1
    simpa [πj, LinearMap.proj_apply] using neg_nonpos.mpr hyj_nonneg
  have hxHyper :
      x ∈ convexHull ℝ P ∩ (-πj) ⁻¹' ({0} : Set ℝ) := by
    refine ⟨hxHull, ?_⟩
    simp [πj, hxj]
  rw [convexHull_inter_hyperplane_eq P (-πj) (0 : ℝ) hP_nonpos] at hxHyper
  have hslice :
      P ∩ (-πj) ⁻¹' ({0} : Set ℝ) = P ∩ {y : Fin n → ℝ | y j = 0} := by
    ext y
    simp [πj]
  rw [hslice] at hxHyper
  exact hxHyper

private theorem mem_convexHull_coordinate_one_slice
    (P : Set (Fin n → ℝ))
    (hP_subset : P ⊆ prefix_unit_box (Nat.le_refl n))
    (j : Fin n)
    {x : Fin n → ℝ}
    (hxHull : x ∈ convexHull ℝ P)
    (hxj : x j = 1) :
    x ∈ convexHull ℝ (P ∩ {y : Fin n → ℝ | y j = 1}) := by
  let πj : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hP_le_one : P ⊆ πj ⁻¹' Set.Iic (1 : ℝ) := by
    intro y hy
    have hyBox : y ∈ prefix_unit_box (Nat.le_refl n) := hP_subset hy
    exact (mem_prefix_unit_box_iff (Nat.le_refl n) y).1 hyBox j |>.2
  have hxHyper :
      x ∈ convexHull ℝ P ∩ πj ⁻¹' ({1} : Set ℝ) := by
    refine ⟨hxHull, ?_⟩
    simp [πj, hxj]
  rw [convexHull_inter_hyperplane_eq P πj (1 : ℝ) hP_le_one] at hxHyper
  have hslice :
      P ∩ πj ⁻¹' ({1} : Set ℝ) = P ∩ {y : Fin n → ℝ | y j = 1} := by
    ext y
    simp [πj]
  rw [hslice] at hxHyper
  exact hxHyper

/-- The Lovász-Schrijver operator is monotone with respect to set inclusion. -/
theorem lovasz_schrijver_N_mono :
    Monotone (lovasz_schrijver_N : Set (Fin n → ℝ) → Set (Fin n → ℝ)) := by
  intro P Q hPQ x hx
  change x ∈ N(P) at hx
  rw [mem_lovasz_schrijver_N_iff] at hx ⊢
  rcases hx with ⟨Y, hY, hcol⟩
  exact ⟨Y, isLovaszSchrijverMatrix_mono hPQ hY, hcol⟩

/-- Under the unit-box assumption on `P`, the one-step Lovász-Schrijver relaxation is contained
in each coordinate lift-and-project hull `(P)_{j}`. -/
theorem lovasz_schrijver_N_subset_coordinate_lift_project_hull
    (P : Set (Fin n → ℝ))
    (hP_subset : P ⊆ prefix_unit_box (Nat.le_refl n))
    (j : Fin n) :
    N(P) ⊆ (P)_{j} := by
  intro x hx
  rw [mem_lovasz_schrijver_N_iff] at hx
  rcases hx with ⟨Y, hY, hcol0⟩
  rw [isLovaszSchrijverMatrix_iff] at hY
  rcases hY with ⟨hSymm, hcone0, hrest, hdiag⟩
  have hxHull : x ∈ convexHull ℝ P := by
    rw [hcol0] at hcone0
    exact mem_convexHull_of_homogenized_point_mem_homogenized_cone P hcone0
  have hsymmEntry : ∀ a b : Fin (n + 1), Y a b = Y b a := by
    intro a b
    simpa using congr_fun (congr_fun hSymm b) a
  have hY00 : Y 0 0 = 1 := by
    simpa [mulVec_lifted_basis, homogenized_point] using congr_fun hcol0 0
  have hYj0 : Y j.succ 0 = x j := by
    simpa [mulVec_lifted_basis, homogenized_point_succ_apply] using congr_fun hcol0 j.succ
  have hY0j : Y 0 j.succ = x j := by
    rw [hsymmEntry 0 j.succ]
    exact hYj0
  have hcol0' : Matrix.mulVec Y (lifted_basis 0) = homogenized_point x := by
    simpa using hcol0
  have hcolCone : Matrix.mulVec Y (lifted_basis j.succ) ∈ homogenized_cone P := by
    simpa using (hrest j).1
  have hdiffCone :
      Matrix.mulVec Y (lifted_basis 0 - lifted_basis j.succ) ∈ homogenized_cone P := by
    simpa using (hrest j).2
  have hxj_nonneg : 0 ≤ x j := by
    simpa [mulVec_lifted_basis, hY0j] using top_nonneg_of_mem_homogenized_cone hcolCone
  have hxj_le_one : x j ≤ 1 := by
    have hdiff_nonneg : 0 ≤ Matrix.mulVec Y (lifted_basis 0 - lifted_basis j.succ) 0 :=
      top_nonneg_of_mem_homogenized_cone hdiffCone
    simpa [Matrix.mulVec_sub, mulVec_lifted_basis, hY00, hY0j] using hdiff_nonneg
  by_cases hxj_zero : x j = 0
  · rw [coordinate_lift_project_hull_def]
    exact
      (convexHull_mono <| by
        intro y hy
        exact Or.inl hy)
        (mem_convexHull_coordinate_zero_slice P hP_subset j hxHull hxj_zero)
  by_cases hxj_one : x j = 1
  · rw [coordinate_lift_project_hull_def]
    exact
      (convexHull_mono <| by
        intro y hy
        exact Or.inr hy)
        (mem_convexHull_coordinate_one_slice P hP_subset j hxHull hxj_one)
  · have hone_sub_nonneg : 0 ≤ 1 - x j := sub_nonneg.mpr hxj_le_one
    rcases exists_convexHull_eq_top_smul_homogenized_point_of_mem_homogenized_cone hcolCone with
      ⟨xOne, hxOneHull, hcolEq⟩
    rcases exists_convexHull_eq_top_smul_homogenized_point_of_mem_homogenized_cone hdiffCone with
      ⟨xZero, hxZeroHull, hdiffEq⟩
    have hdiagj : Y j.succ j.succ = Y j.succ 0 := hdiag j
    have hcolEq' :
        Matrix.mulVec Y (lifted_basis j.succ) = (x j) • homogenized_point xOne := by
      simpa [mulVec_lifted_basis, hY0j] using hcolEq
    have hdiffEq' :
        Matrix.mulVec Y (lifted_basis 0 - lifted_basis j.succ) =
          (1 - x j) • homogenized_point xZero := by
      simpa [Matrix.mulVec_sub, mulVec_lifted_basis, hY00, hY0j] using hdiffEq
    have hxOneFace : xOne j = 1 := by
      have hxj_ne_zero : x j ≠ 0 := hxj_zero
      have hcoord : x j = x j * xOne j := by
        simpa [mulVec_lifted_basis, homogenized_point, hdiagj, hYj0] using
          congr_fun hcolEq' j.succ
      have hmul : x j * (xOne j - 1) = 0 := by
        nlinarith [hcoord]
      rcases mul_eq_zero.mp hmul with hzero | hface
      · exact False.elim (hxj_ne_zero hzero)
      · linarith
    have hxZeroFace : xZero j = 0 := by
      have hcoord : 1 - x j = 0 ∨ xZero j = 0 := by
        simpa [Matrix.mulVec_sub, mulVec_lifted_basis, homogenized_point, hdiagj, hYj0] using
          congr_fun hdiffEq' j.succ
      rcases hcoord with hzero | hface
      · have hxj_eq_one : x j = 1 := by
          linarith
        exact False.elim (hxj_one hxj_eq_one)
      · exact hface
    have hxZeroCoord : xZero ∈ (P)_{j} := by
      rw [coordinate_lift_project_hull_def]
      exact
        (convexHull_mono <| by
          intro y hy
          exact Or.inl hy)
          (mem_convexHull_coordinate_zero_slice P hP_subset j hxZeroHull hxZeroFace)
    have hxOneCoord : xOne ∈ (P)_{j} := by
      rw [coordinate_lift_project_hull_def]
      exact
        (convexHull_mono <| by
          intro y hy
          exact Or.inr hy)
          (mem_convexHull_coordinate_one_slice P hP_subset j hxOneHull hxOneFace)
    have hsumCols :
        Matrix.mulVec Y (lifted_basis j.succ) +
            Matrix.mulVec Y (lifted_basis 0 - lifted_basis j.succ) =
          Matrix.mulVec Y (lifted_basis 0) := by
      ext k
      simp [Matrix.mulVec_sub, mulVec_lifted_basis]
    have hcomb :
        x = (x j) • xOne + (1 - x j) • xZero := by
      have hsumVec :
          homogenized_point x =
            (x j) • homogenized_point xOne + (1 - x j) • homogenized_point xZero := by
        calc
          homogenized_point x = Matrix.mulVec Y (lifted_basis 0) := hcol0'.symm
          _ =
              Matrix.mulVec Y (lifted_basis j.succ) +
                Matrix.mulVec Y (lifted_basis 0 - lifted_basis j.succ) := by
            symm
            exact hsumCols
          _ = (x j) • homogenized_point xOne + (1 - x j) • homogenized_point xZero := by
            rw [hcolEq', hdiffEq']
      funext i
      have hcoord := congr_fun hsumVec i.succ
      simpa [homogenized_point] using hcoord
    have hconvCoord : Convex ℝ ((P)_{j}) := by
      rw [coordinate_lift_project_hull_def]
      exact convex_convexHull ℝ _
    have hcombMem : (x j) • xOne + (1 - x j) • xZero ∈ (P)_{j} := by
      exact hconvCoord hxOneCoord hxZeroCoord hxj_nonneg hone_sub_nonneg (by ring)
    exact hcomb ▸ hcombMem

private theorem coordinate_lift_project_hull_mono
    {P Q : Set (Fin n → ℝ)}
    (hPQ : P ⊆ Q)
    (j : Fin n) :
    (P)_{j} ⊆ (Q)_{j} := by
  rw [coordinate_lift_project_hull_def, coordinate_lift_project_hull_def]
  exact convexHull_mono <| by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl ⟨hPQ hx.1, hx.2⟩
    · exact Or.inr ⟨hPQ hx.1, hx.2⟩

/-- For a convex set `P`, the Lovász-Schrijver iterates form an antitone sequence in the subset
order. -/
theorem lovasz_schrijver_iterates_antitone
    (P : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P) :
    Antitone (fun t : ℕ ↦ (lovasz_schrijver_N^[t]) P) :=
  Monotone.antitone_iterate_of_map_le lovasz_schrijver_N_mono
    (lovasz_schrijver_N_subset P hP_convex)

/-- For a convex set `P`, every Lovász-Schrijver iterate remains contained in `P`. -/
theorem lovasz_schrijver_iterate_subset_self
    (P : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P)
    (t : ℕ) :
    (lovasz_schrijver_N^[t]) P ⊆ P := by
  simpa using lovasz_schrijver_iterates_antitone P hP_convex (Nat.zero_le t)

/-- For a convex set `P`, the Lovász-Schrijver iterates form a descending chain
`P ⊇ N(P) ⊇ N(N(P)) ⊇ ⋯`; equivalently,
`(lovasz_schrijver_N^[t + 1]) P ⊆ (lovasz_schrijver_N^[t]) P` for every `t`. -/
theorem lovasz_schrijver_iterates_descend
    (P : Set (Fin n → ℝ))
    (hP_convex : Convex ℝ P)
    (t : ℕ) :
    (lovasz_schrijver_N^[t + 1]) P ⊆ (lovasz_schrijver_N^[t]) P := by
  simpa using lovasz_schrijver_iterates_antitone P hP_convex (Nat.le_succ t)

/-- Theorem 10.10 (1), pure binary case. For a polyhedron `P`, the Lovász-Schrijver iterates form a descending
chain `P ⊇ N(P) ⊇ N(N(P)) ⊇ ⋯`; equivalently,
`(lovasz_schrijver_N^[t + 1]) P ⊆ (lovasz_schrijver_N^[t]) P` for every `t`. -/
theorem lovasz_schrijver_iterates_descend_of_is_polyhedron
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (t : ℕ) :
    (lovasz_schrijver_N^[t + 1]) P ⊆ (lovasz_schrijver_N^[t]) P :=
  lovasz_schrijver_iterates_descend P (convex_of_is_polyhedron hP_polyhedron) t

private theorem convexHull_zero_one_points_subset_lovasz_schrijver_iterate
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P) :
    ∀ t : ℕ,
      convexHull ℝ (zero_one_points (Nat.le_refl n) P) ⊆ (lovasz_schrijver_N^[t]) P
  | 0 => by
      have hP_convex : Convex ℝ P := convex_of_is_polyhedron hP_polyhedron
      refine convexHull_min ?_ hP_convex
      intro x hx
      exact (mem_zero_one_points_iff (Nat.le_refl n) P x).1 hx |>.1
  | t + 1 => by
      let S := zero_one_points (Nat.le_refl n) P
      calc
        convexHull ℝ S ⊆
            convexHull ℝ (zero_one_points (Nat.le_refl n) ((lovasz_schrijver_N^[t]) P)) := by
              refine convexHull_mono ?_
              intro x hx
              rw [mem_zero_one_points_iff (Nat.le_refl n) ((lovasz_schrijver_N^[t]) P) x]
              refine ⟨?_, ?_⟩
              · exact convexHull_zero_one_points_subset_lovasz_schrijver_iterate P
                  hP_polyhedron t (subset_convexHull ℝ S hx)
              · exact (mem_zero_one_points_iff (Nat.le_refl n) P x).1 hx |>.2
        _ ⊆ N₊((lovasz_schrijver_N^[t]) P) :=
          convexHull_zero_one_points_subset_lovasz_schrijver_N_plus ((lovasz_schrijver_N^[t]) P)
        _ ⊆ N((lovasz_schrijver_N^[t]) P) :=
          lovasz_schrijver_N_plus_subset_N ((lovasz_schrijver_N^[t]) P)
        _ = (lovasz_schrijver_N^[t + 1]) P := by
          simp [Function.iterate_succ_apply']

private theorem lovasz_schrijver_iterate_subset_sequential_convexification
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_subset : P ⊆ prefix_unit_box (Nat.le_refl n)) :
    ∀ {t : ℕ}, (ht : t ≤ n) →
      (lovasz_schrijver_N^[t]) P ⊆ sequential_convexification_iter (Nat.le_refl n) P ht
  | 0, ht => by
      simp [sequential_convexification_iter_zero (Nat.le_refl n) P]
  | t + 1, ht => by
      have ht_prev : t ≤ n := Nat.le_of_succ_le ht
      calc
        (lovasz_schrijver_N^[t + 1]) P
            = N((lovasz_schrijver_N^[t]) P) := by
                simp [Function.iterate_succ_apply']
        _ ⊆ ((lovasz_schrijver_N^[t]) P)_{
              Fin.castLE (Nat.le_refl n) ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩} :=
            lovasz_schrijver_N_subset_coordinate_lift_project_hull ((lovasz_schrijver_N^[t]) P)
              (by
                intro x hx
                exact hP_subset <|
                  lovasz_schrijver_iterate_subset_self P
                    (convex_of_is_polyhedron hP_polyhedron) t hx)
              (Fin.castLE (Nat.le_refl n) ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩)
        _ ⊆ (sequential_convexification_iter (Nat.le_refl n) P ht_prev)_{
              Fin.castLE (Nat.le_refl n) ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩} :=
            coordinate_lift_project_hull_mono
              (lovasz_schrijver_iterate_subset_sequential_convexification P hP_polyhedron
                hP_subset ht_prev)
              (Fin.castLE (Nat.le_refl n) ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩)
        _ = sequential_convexification_iter (Nat.le_refl n) P ht := by
            rw [sequential_convexification_iter_succ (Nat.le_refl n) P ht]

/-- Theorem 10.10 (2), pure binary case. Let `P ⊆ [0,1]^n`, let
`S = {x ∈ P : x_j ∈ {0,1} for j = 1, …, n}`, and let `N` denote the Lovász-Schrijver iterate
operator. Then `Nⁿ(P) = conv(S)`. Here `S` is formalized as
`zero_one_points (Nat.le_refl n) P`. -/
theorem lovasz_schrijver_nth_iterate_eq_convexHull_zero_one_points
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_subset : P ⊆ prefix_unit_box (Nat.le_refl n)) :
    (lovasz_schrijver_N^[n]) P = convexHull ℝ (zero_one_points (Nat.le_refl n) P) := by
  refine Set.Subset.antisymm ?_ ?_
  · calc
      (lovasz_schrijver_N^[n]) P ⊆
          sequential_convexification_iter (Nat.le_refl n) P (Nat.le_refl n) :=
        lovasz_schrijver_iterate_subset_sequential_convexification P hP_polyhedron hP_subset
          (Nat.le_refl n)
      _ = convexHull ℝ (zero_one_points (Nat.le_refl n) P) :=
        sequential_convexification_iter_eq_convexHull_zero_one_points
          (Nat.le_refl n) P hP_polyhedron hP_subset
  · exact convexHull_zero_one_points_subset_lovasz_schrijver_iterate P hP_polyhedron n

end Theorem1010

/-! ### Theorem 10.10 with continuous variables

The ambient dimension is `d`, of which only the first `n` coordinates are binary.
The columns of products have length `d`. In particular the two homogeneous systems
must retain recession directions at height zero when continuous variables are unbounded.
-/

namespace MixedLovaszSchrijver

open scoped Matrix

variable {d n m : ℕ} {P : Set (Fin d → ℝ)} {t u : ℝ} {v w : Fin d → ℝ}

/-- A homogeneous column of the mixed lift, with the recession cone at height zero. -/
def Column (P : Set (Fin d → ℝ)) (t : ℝ) (v : Fin d → ℝ) : Prop :=
  (0 < t ∧ ∃ x ∈ P, v = t • x) ∨ (t = 0 ∧ v ∈ recessionCone P)

/-- Any finite presentation gives the same column constraints, including at height zero. -/
theorem column_iff_mulVec_le (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hne : (polyhedron_le_set A b).Nonempty) :
    Column (polyhedron_le_set A b) t v ↔ 0 ≤ t ∧ A *ᵥ v ≤ t • b := by
  unfold Column
  rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hne]
  constructor
  · rintro (⟨ht, x, hx, rfl⟩ | ⟨rfl, hv⟩)
    · rw [Matrix.mulVec_smul]
      exact ⟨ht.le, fun i => mul_le_mul_of_nonneg_left (hx i) ht.le⟩
    · rw [zero_smul]
      exact ⟨le_rfl, hv⟩
  · rintro ⟨ht, hv⟩
    rcases ht.eq_or_lt with he | hp
    · rw [← he, zero_smul] at hv
      exact Or.inr ⟨he.symm, hv⟩
    · refine Or.inl ⟨hp, t⁻¹ • v, ?_, (smul_inv_smul₀ hp.ne' v).symm⟩
      rw [mem_polyhedron_le_set_iff, Matrix.mulVec_smul]
      calc
        t⁻¹ • (A *ᵥ v) ≤ t⁻¹ • (t • b) :=
          fun i => mul_le_mul_of_nonneg_left (hv i) (inv_nonneg.mpr ht)
        _ = b := inv_smul_smul₀ hp.ne' b

private theorem Column.smul (hv : Column P t v) {a : ℝ} (ha : 0 ≤ a) :
    Column P (a * t) (a • v) := by
  rcases ha.eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_smul]
    exact Or.inr ⟨rfl, zero_mem_recessionCone⟩
  rcases hv with ⟨ht, x, hx, rfl⟩ | ⟨rfl, hv⟩
  · exact Or.inl ⟨mul_pos hp ht, x, hx, smul_smul a t x⟩
  · exact Or.inr ⟨mul_zero a, smul_mem_recessionCone hv ha⟩

private theorem Column.add (hv : Column P t v) (hw : Column P u w) (hc : Convex ℝ P) :
    Column P (t + u) (v + w) := by
  rcases hv with ⟨ht, x, hx, rfl⟩ | ⟨rfl, hv⟩ <;>
    rcases hw with ⟨hu, y, hy, rfl⟩ | ⟨rfl, hw⟩
  · have hs := add_pos ht hu
    refine Or.inl ⟨hs, _, hc hx hy (div_nonneg ht.le hs.le) (div_nonneg hu.le hs.le)
      (by rw [← add_div, div_self hs.ne']), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  · rw [add_zero]
    refine Or.inl ⟨ht, _, hw hx t⁻¹ (by positivity), ?_⟩
    rw [smul_add, smul_inv_smul₀ ht.ne']
  · rw [zero_add, add_comm v]
    refine Or.inl ⟨hu, _, hv hy u⁻¹ (by positivity), ?_⟩
    rw [smul_add, smul_inv_smul₀ hu.ne']
  · exact Or.inr ⟨zero_add _, (recessionPointedCone ℝ P).add_mem hv hw⟩

/-- Linear Lovász–Schrijver step (Sect. 10.3.1). The shared products are symmetric
on the binary block. Each column carries the products with all continuous coordinates.
Keeping the original constraints also defines the identity step for `n = 0`. -/
def step (h : n ≤ d) (P : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | x ∈ P ∧ ∃ Y : Fin n → Fin d → ℝ,
    (∀ i j, Y i (Fin.castLE h j) = Y j (Fin.castLE h i)) ∧
    ∀ j, Y j (Fin.castLE h j) = x (Fin.castLE h j) ∧
      Column P (x (Fin.castLE h j)) (Y j) ∧
      Column P (1 - x (Fin.castLE h j)) (x - Y j)}

/-- For a system in the book's box, the two sets of linearized rows are exactly
the projected mixed step. The Chapter 3 convention reverses all inequality signs. -/
theorem mem_step_iff_linearized (h : n ≤ d) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (hb : polyhedron_le_set A b ⊆ prefix_unit_box h)
    (x : Fin d → ℝ) :
    x ∈ step h (polyhedron_le_set A b) ↔ A *ᵥ x ≤ b ∧ ∃ Y : Fin n → Fin d → ℝ,
      (∀ i j, Y i (Fin.castLE h j) = Y j (Fin.castLE h i)) ∧
      ∀ j, Y j (Fin.castLE h j) = x (Fin.castLE h j) ∧
        A *ᵥ Y j ≤ x (Fin.castLE h j) • b ∧
        A *ᵥ (x - Y j) ≤ (1 - x (Fin.castLE h j)) • b := by
  constructor
  · rintro ⟨hx, Y, hs, hy⟩
    refine ⟨hx, Y, hs, fun j => ?_⟩
    obtain ⟨hd, h₁, h₀⟩ := hy j
    exact ⟨hd, ((column_iff_mulVec_le A b ⟨x, hx⟩).mp h₁).2,
      ((column_iff_mulVec_le A b ⟨x, hx⟩).mp h₀).2⟩
  · rintro ⟨hx, Y, hs, hy⟩
    refine ⟨hx, Y, hs, fun j => ?_⟩
    obtain ⟨hd, h₁, h₀⟩ := hy j
    obtain ⟨hl, hu⟩ := hb (show x ∈ polyhedron_le_set A b from hx) j
    exact ⟨hd, (column_iff_mulVec_le A b ⟨x, hx⟩).mpr ⟨hl, h₁⟩,
      (column_iff_mulVec_le A b ⟨x, hx⟩).mpr ⟨sub_nonneg.mpr hu, h₀⟩⟩

/-- With at least one binary coordinate, adding the two groups of rows recovers
the original inequalities. Thus no extra constraint is needed in the lift. -/
theorem mem_step_iff_products (h : n ≤ d) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hb : polyhedron_le_set A b ⊆ prefix_unit_box h) (x : Fin d → ℝ) :
    x ∈ step h (polyhedron_le_set A b) ↔ ∃ Y : Fin n → Fin d → ℝ,
      (∀ i j, Y i (Fin.castLE h j) = Y j (Fin.castLE h i)) ∧
      ∀ j, Y j (Fin.castLE h j) = x (Fin.castLE h j) ∧
        A *ᵥ Y j ≤ x (Fin.castLE h j) • b ∧
        A *ᵥ (x - Y j) ≤ (1 - x (Fin.castLE h j)) • b := by
  rw [mem_step_iff_linearized h A b hb]
  refine and_iff_right_of_imp ?_
  rintro ⟨Y, _, hy⟩
  obtain ⟨_, h₁, h₀⟩ := hy ⟨0, hn⟩
  have hs := add_le_add h₁ h₀
  rw [← Matrix.mulVec_add, add_sub_cancel, ← add_smul, add_sub_cancel, one_smul] at hs
  exact hs

-- The lifted space has a product of function types. Choose bases only for the
-- projection argument, so the actual inequalities retain their natural indices.
private theorem image_rows {E ι : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    (π : E →ₗ[ℝ] (Fin d → ℝ)) (L : E →ₗ[ℝ] (ι → ℝ)) (b : ι → ℝ) :
    is_polyhedron (π '' {z | L z ≤ b}) := by
  let e := (Module.finBasis ℝ E).equivFun.symm
  let r := (Fintype.equivFin ι).symm
  let T := LinearMap.pi (fun i => (LinearMap.proj (r i)).comp (L.comp e.toLinearMap))
  let A := LinearMap.toMatrix' T
  have he : π '' {z | L z ≤ b} =
      (π.comp e.toLinearMap) '' (polyhedron_le_set A (b ∘ r)) := by
    have hm (z) : z ∈ polyhedron_le_set A (b ∘ r) ↔ L (e z) ≤ b := by
      rw [mem_polyhedron_le_set_iff]
      change (LinearMap.toMatrix' T) *ᵥ z ≤ b ∘ r ↔ _
      rw [LinearMap.toMatrix'_mulVec]
      exact (r.surjective.forall (p := fun i => L (e z) i ≤ b i)).symm
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.symm z, (hm _).mpr ?_, ?_⟩
      · rwa [e.apply_symm_apply]
      · exact congrArg π (e.apply_symm_apply z)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, (hm _).mp hz, rfl⟩
  rw [he]
  exact linearImage_isPolyhedron_of_polyhedron _ _ ⟨_, _, _, rfl⟩

/-- Each linearized lift has finitely many rows and projects to a polyhedron. -/
theorem is_polyhedron_step (h : n ≤ d) (hp : is_polyhedron P)
    (hb : P ⊆ prefix_unit_box h) : is_polyhedron (step h P) := by
  obtain ⟨m, A, b, rfl⟩ := hp
  let E := (Fin d → ℝ) × (Fin n → Fin d → ℝ)
  let I := Fin m ⊕ (Fin n × Fin n) ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin m) ⊕ (Fin n × Fin m)
  let k := Fin.castLE h
  let rows (z : E) : I → ℝ :=
    Sum.elim (A *ᵥ z.1) <|
    Sum.elim (fun ij => z.2 ij.1 (k ij.2) - z.2 ij.2 (k ij.1)) <|
    Sum.elim (fun j => z.2 j (k j) - z.1 (k j)) <|
    Sum.elim (fun j => z.1 (k j) - z.2 j (k j)) <|
    Sum.elim (fun ji => (A *ᵥ z.2 ji.1) ji.2 - z.1 (k ji.1) * b ji.2)
      (fun ji => (A *ᵥ (z.1 - z.2 ji.1)) ji.2 + z.1 (k ji.1) * b ji.2)
  let rhs : I → ℝ := Sum.elim b <| Sum.elim 0 <| Sum.elim 0 <| Sum.elim 0 <|
    Sum.elim 0 (fun ji => b ji.2)
  let L : E →ₗ[ℝ] (I → ℝ) :=
    { toFun := rows
      map_add' := by
        intro x y
        ext (i | i | i | i | i | i) <;>
          simp [E, rows, Matrix.mulVec_add, Matrix.mulVec_sub] <;> ring
      map_smul' := by
        intro c x
        ext (i | i | i | i | i | i) <;>
          simp [E, rows, Matrix.mulVec_smul, Matrix.mulVec_sub] <;> ring }
  have hm (x : Fin d → ℝ) (Y : Fin n → Fin d → ℝ) :
      L (x, Y) ≤ rhs ↔ A *ᵥ x ≤ b ∧
        (∀ i j, Y i (k j) = Y j (k i)) ∧
        ∀ j, Y j (k j) = x (k j) ∧ A *ᵥ Y j ≤ x (k j) • b ∧
          A *ᵥ (x - Y j) ≤ (1 - x (k j)) • b := by
    change (∀ i, rows (x, Y) i ≤ rhs i) ↔ _
    simp only [I, Sum.forall, Prod.forall, rows, rhs, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, sub_nonpos]
    constructor
    · rintro ⟨ho, hs, hd, hd', h₁, h₀⟩
      refine ⟨ho, fun i j => le_antisymm (hs i j) (hs j i),
        fun j => ⟨le_antisymm (hd j) (hd' j), h₁ j, fun i => ?_⟩⟩
      simp only [Pi.smul_apply, smul_eq_mul, sub_mul, one_mul]
      exact le_sub_iff_add_le.mpr (h₀ j i)
    · rintro ⟨ho, hs, hy⟩
      refine ⟨ho, fun i j => (hs i j).le, fun j => (hy j).1.le, fun j => (hy j).1.ge,
        fun j => (hy j).2.1, fun j i => ?_⟩
      have hi := (hy j).2.2 i
      simp only [Pi.smul_apply, smul_eq_mul, sub_mul, one_mul] at hi
      exact le_sub_iff_add_le.mp hi
  have he : step h (polyhedron_le_set A b) =
      (LinearMap.fst ℝ (Fin d → ℝ) (Fin n → Fin d → ℝ)) '' {z | L z ≤ rhs} := by
    ext x
    rw [mem_step_iff_linearized h A b hb]
    constructor
    · rintro ⟨hx, Y, hy⟩
      exact ⟨(x, Y), (hm x Y).mpr ⟨hx, hy⟩, rfl⟩
    · rintro ⟨⟨z, Y⟩, hz, rfl⟩
      exact ⟨((hm z Y).mp hz).1, Y, ((hm z Y).mp hz).2⟩
  rw [he]
  exact image_rows _ L rhs

/-- Convex combinations can be taken column by column in a common lift. -/
theorem convex_step (h : n ≤ d) (hc : Convex ℝ P) : Convex ℝ (step h P) := by
  rintro x ⟨hx, Y, hs, hy⟩ z ⟨hz, W, hr, hw⟩ a b ha hb hab
  refine ⟨hc hx hz ha hb hab, fun j => a • Y j + b • W j, ?_, ?_⟩
  · intro i j
    simp only [Pi.add_apply, Pi.smul_apply, hs i j, hr i j]
  · intro j
    obtain ⟨hd, h₁, h₀⟩ := hy j
    obtain ⟨hd', h₁', h₀'⟩ := hw j
    refine ⟨?_, (h₁.smul ha).add (h₁'.smul hb) hc, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, hd, hd']
    · have hc₀ := (h₀.smul ha).add (h₀'.smul hb) hc
      rw [smul_sub, smul_sub, sub_add_sub_comm] at hc₀
      have he : a * (1 - x (Fin.castLE h j)) + b * (1 - z (Fin.castLE h j)) =
          1 - (a * x (Fin.castLE h j) + b * z (Fin.castLE h j)) := by linarith
      rw [he] at hc₀
      exact hc₀

/-- Products `xⱼ • x` witness feasibility of each mixed point at every step. -/
theorem zero_one_points_subset_step (h : n ≤ d) :
    zero_one_points h P ⊆ step h P := by
  intro x hx
  obtain ⟨hp, hb⟩ := (mem_zero_one_points_iff h P x).mp hx
  refine ⟨hp, fun j => x (Fin.castLE h j) • x, fun i j => mul_comm _ _, ?_⟩
  intro j
  have hz : Column P 0 0 := Or.inr ⟨rfl, zero_mem_recessionCone⟩
  have ho : Column P 1 x := Or.inl ⟨one_pos, x, hp, (one_smul ℝ x).symm⟩
  rcases hb j with hj | hj <;> simp [hj, hz, ho]

/-- Restrict one product column to obtain the two faces for the chosen binary index.
At either endpoint the original point is already on a face. -/
theorem step_subset_coordinate_lift_project_hull (h : n ≤ d) (j : Fin n) :
    step h P ⊆ (P)_{Fin.castLE h j} := by
  rintro x ⟨hx, Y, _, hy⟩
  rw [coordinate_lift_project_hull_def]
  obtain ⟨hd, h₁, h₀⟩ := hy j
  rcases h₁ with ⟨hp, y, hy, he⟩ | ⟨he, _⟩
  · rcases h₀ with ⟨hq, z, hz, hf⟩ | ⟨hf, _⟩
    · let k := Fin.castLE h j
      have hyk : y k = 1 := by
        apply mul_left_cancel₀ hp.ne'
        rw [mul_one]
        exact (congrFun he k).symm.trans hd
      have hzk : z k = 0 := by
        apply mul_left_cancel₀ hq.ne'
        rw [mul_zero]
        exact (congrFun hf k).symm.trans (sub_eq_zero.mpr hd.symm)
      have hsum : x k • y + (1 - x k) • z = x := by
        rw [← he, ← hf, add_sub_cancel]
      rw [← hsum]
      have hc : Convex ℝ (convexHull ℝ
          ((P ∩ {x | x k = 0}) ∪ (P ∩ {x | x k = 1}))) := convex_convexHull ℝ _
      refine hc (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) hp.le hq.le (by ring)
      · exact Or.inr ⟨hy, hyk⟩
      · exact Or.inl ⟨hz, hzk⟩
    · exact subset_convexHull ℝ _ (Or.inr ⟨hx, (sub_eq_zero.mp hf).symm⟩)
  · exact subset_convexHull ℝ _ (Or.inl ⟨hx, he⟩)

/-- The iterates descend, starting from the original set. -/
theorem iterates_descend (h : n ≤ d) (P : Set (Fin d → ℝ)) (k : ℕ) :
    (step h)^[k + 1] P ⊆ (step h)^[k] P := by
  rw [iterate_succ_apply']
  exact fun _ hx => hx.1

/-- The next round always admits a finite system, still with the same binary bounds. -/
theorem is_polyhedron_iterate (h : n ≤ d) (hp : is_polyhedron P)
    (hb : P ⊆ prefix_unit_box h) (k : ℕ) :
    is_polyhedron ((step h)^[k] P) ∧ (step h)^[k] P ⊆ prefix_unit_box h := by
  induction k with
  | zero => exact ⟨hp, hb⟩
  | succ k ih =>
    refine ⟨?_, (iterates_descend h P k).trans ih.2⟩
    rw [iterate_succ_apply']
    exact is_polyhedron_step h ih.1 ih.2

private theorem convex_iterate (h : n ≤ d) (hc : Convex ℝ P) (k : ℕ) :
    Convex ℝ ((step h)^[k] P) := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [iterate_succ_apply']; exact convex_step h ih

/-- Each lift retains every point with an integral binary block, and hence their hull. -/
theorem convexHull_subset_iterate (h : n ≤ d) (hc : Convex ℝ P) (k : ℕ) :
    convexHull ℝ (zero_one_points h P) ⊆ (step h)^[k] P := by
  refine convexHull_min ?_ (convex_iterate h hc k)
  intro x hx
  induction k with
  | zero => exact hx.1
  | succ k ih =>
    rw [iterate_succ_apply']
    exact zero_one_points_subset_step h ⟨ih, hx.2⟩

/-- The first `k` rounds imply the sequential convexification on the first `k` indices. -/
theorem iterate_subset_sequential_convexification (h : n ≤ d) (P : Set (Fin d → ℝ))
    {k : ℕ} (hk : k ≤ n) :
    (step h)^[k] P ⊆ sequential_convexification_iter h P hk := by
  induction k with
  | zero => simp [sequential_convexification_iter_zero]
  | succ k ih =>
    rw [iterate_succ_apply', sequential_convexification_iter_succ h P hk]
    exact (step_subset_coordinate_lift_project_hull h ⟨k, hk⟩).trans
      (coordinate_lift_project_hull_mono (ih (Nat.le_of_succ_le hk)) _)

/-- Theorem 10.10. For `n` binary variables and `p` continuous variables the linear
Lovász–Schrijver relaxations descend and reach the mixed hull in `n` rounds. -/
theorem mixed_iterates_descend_and_nth_eq_convexHull {p : ℕ}
    (P : Set (Fin (n + p) → ℝ)) (hp : is_polyhedron P)
    (hb : P ⊆ prefix_unit_box (Nat.le_add_right n p)) :
    let h := Nat.le_add_right n p
    (∀ k : ℕ, (step h)^[k + 1] P ⊆ (step h)^[k] P) ∧
      (step h)^[n] P = convexHull ℝ (zero_one_points h P) := by
  intro h
  refine ⟨iterates_descend h P, Set.Subset.antisymm ?_
    (convexHull_subset_iterate h (convex_of_is_polyhedron hp) n)⟩
  rw [← sequential_convexification_iter_eq_convexHull_zero_one_points h P hp hb]
  exact iterate_subset_sequential_convexification h P (Nat.le_refl n)

end MixedLovaszSchrijver

namespace MixedLovaszSchrijver

variable {n d : ℕ} {P : Set (Fin d → ℝ)}

/-- Only the binary block is tested for positive semidefiniteness (p. 395). -/
def binaryBlock (h : n ≤ d) (x : Fin d → ℝ) (Y : Fin n → Fin d → ℝ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ
  | none, none => 1
  | none, some j | some j, none => x (Fin.castLE h j)
  | some i, some j => Y i (Fin.castLE h j)

def stepPlus (h : n ≤ d) (P : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | x ∈ P ∧ ∃ Y : Fin n → Fin d → ℝ,
    (binaryBlock h x Y).PosSemidef ∧
    (∀ i j, Y i (Fin.castLE h j) = Y j (Fin.castLE h i)) ∧
    ∀ j, Y j (Fin.castLE h j) = x (Fin.castLE h j) ∧
      Column P (x (Fin.castLE h j)) (Y j) ∧
      Column P (1 - x (Fin.castLE h j)) (x - Y j)}

/-- Convex combinations can be taken column by column in a common lift. -/
theorem convex_stepPlus (h : n ≤ d) (hc : Convex ℝ P) : Convex ℝ (stepPlus h P) := by
  rintro x ⟨hx, Y, hyps, hs, hy⟩ z ⟨hz, W, hwps, hr, hw⟩ a b ha hb hab
  refine ⟨hc hx hz ha hb hab, fun j => a • Y j + b • W j, ?_, ?_, ?_⟩
  · have e : binaryBlock h (a • x + b • z) (fun j => a • Y j + b • W j) =
        a • binaryBlock h x Y + b • binaryBlock h z W := by
      ext i j
      cases i <;> cases j <;> simp [binaryBlock,hab]
    rw [e]
    exact (hyps.smul ha).add (hwps.smul hb)
  · intro i j
    simp only [Pi.add_apply, Pi.smul_apply, hs i j, hr i j]
  · intro j
    obtain ⟨hd, h₁, h₀⟩ := hy j
    obtain ⟨hd', h₁', h₀'⟩ := hw j
    refine ⟨?_, (h₁.smul ha).add (h₁'.smul hb) hc, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, hd, hd']
    · have hc₀ := (h₀.smul ha).add (h₀'.smul hb) hc
      rw [smul_sub, smul_sub, sub_add_sub_comm] at hc₀
      have he : a * (1 - x (Fin.castLE h j)) + b * (1 - z (Fin.castLE h j)) =
          1 - (a * x (Fin.castLE h j) + b * z (Fin.castLE h j)) := by linarith
      rw [he] at hc₀
      exact hc₀

/-- Products `xⱼ • x` witness feasibility of each mixed point at every step. -/
theorem zero_one_points_subset_stepPlus (h : n ≤ d) :
    zero_one_points h P ⊆ stepPlus h P := by
  intro x hx
  obtain ⟨hp, hb⟩ := (mem_zero_one_points_iff h P x).mp hx
  refine ⟨hp, fun j => x (Fin.castLE h j) • x, ?_, fun i j => mul_comm _ _, ?_⟩
  · let u : Option (Fin n) → ℝ := fun i => i.elim 1 (fun j => x (Fin.castLE h j))
    have e : binaryBlock h x (fun j => x (Fin.castLE h j) • x) = Matrix.vecMulVec u u := by
      ext i j
      cases i <;> cases j <;> simp [u,binaryBlock,Matrix.vecMulVec]
    rw [e]
    simpa using Matrix.posSemidef_vecMulVec_self_star u
  intro j
  have hz : Column P 0 0 := Or.inr ⟨rfl, zero_mem_recessionCone⟩
  have ho : Column P 1 x := Or.inl ⟨one_pos, x, hp, (one_smul ℝ x).symm⟩
  rcases hb j with hj | hj <;> simp [hj, hz, ho]


/-- Lemma 10.7 with all continuous coordinates retained. -/
theorem mixed_inclusions (h : n ≤ d) (hc : Convex ℝ P) :
    convexHull ℝ (zero_one_points h P) ⊆ stepPlus h P ∧
    stepPlus h P ⊆ step h P ∧ step h P ⊆ P := by
  refine ⟨convexHull_min (zero_one_points_subset_stepPlus h) (convex_stepPlus h hc),
    ?_, fun _ hx => hx.1⟩
  rintro x ⟨hx,Y,_,hs,hy⟩
  exact ⟨hx,Y,hs,hy⟩

end MixedLovaszSchrijver
