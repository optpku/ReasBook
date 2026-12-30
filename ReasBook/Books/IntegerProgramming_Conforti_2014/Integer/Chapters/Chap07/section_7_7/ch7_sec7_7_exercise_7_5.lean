/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_2.ch7_sec7_2_proposition_7_2

-- Exercise 7.5 is a source-facing companion to Proposition 7.2, so this file reuses the
-- Chapter 7.2 owner API for binary last-coordinate lifting instead of restating a local copy.

noncomputable section

section Exercise75

variable {n : ℕ}

/-- Exercise 7.5. In the `Fin (n + 1)` indexing convention of Proposition 7.2, let
`S ⊆ {0,1}^(n+1)` and suppose `∑_{i < n} αᵢ xᵢ ≤ β` is valid on `S ∩ {x_last = 1}`. If the
maximum of `∑_{i < n} αᵢ xᵢ` on `S ∩ {x_last = 0}` is attained, then the lifted inequality
`∑_{i < n} αᵢ xᵢ + λ x_last ≤ β + λ`, with
`λ = max {∑_{i < n} αᵢ xᵢ | x ∈ S, x_last = 0} - β`, is valid for `conv(S)`. The
nonemptiness of the `x_last = 0` slice is already encoded by the maximum-attainment hypothesis. -/
theorem binary_last_coordinate_lifting_from_one_slice_valid
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) (Set.univ : Set (Fin (n + 1) → ℝ)))
    (hvalid_one :
      is_valid_inequality
        (S ∩ last_coordinate_eq_set n 1)
        (Fin.snoc α 0)
        β)
    (hmax :
      IsGreatest
        (last_coordinate_slice_values S α 0)
        (sSup (last_coordinate_slice_values S α 0))) :
    is_valid_inequality
      (convexHull ℝ S)
      (Fin.snoc α
        (sSup (last_coordinate_slice_values S α 0) - β))
      (β + (sSup (last_coordinate_slice_values S α 0) - β)) := by
  -- Reduce validity on the convex hull to validity on the original binary set `S`.
  refine (is_valid_inequality_convexHull_iff).2 ?_
  intro x hxS
  have hxlast_binary :
      x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 :=
    (mem_zero_one_points_univ_iff.mp (hS_binary hxS)) (Fin.last n)
  rcases hxlast_binary with hxlast0 | hxlast1
  · -- On the `x_last = 0` slice, bound the partial objective by the attained slice supremum.
    have hxslice :
        partial_lifting_value α x ∈ last_coordinate_slice_values S α 0 := by
      exact mem_last_coordinate_slice_values_iff.mpr ⟨x, hxS, hxlast0, rfl⟩
    have hpartial_le :
        partial_lifting_value α x ≤ sSup (last_coordinate_slice_values S α 0) :=
      hmax.2 hxslice
    have hbound :
        partial_lifting_value α x ≤
          β + (sSup (last_coordinate_slice_values S α 0) - β) := by
      linarith
    simpa [dotProduct_last_coordinate_lifting_coeffs, hxlast0] using hbound
  · -- On the `x_last = 1` slice, reuse the given valid inequality before adding the lift.
    have hpartial_le :
        partial_lifting_value α x ≤ β := by
      simpa [dotProduct_last_coordinate_lifting_coeffs, hxlast1] using
        hvalid_one ⟨hxS, mem_last_coordinate_eq_set_iff.mpr hxlast1⟩
    have hbound :
        partial_lifting_value α x + (sSup (last_coordinate_slice_values S α 0) - β) ≤
          β + (sSup (last_coordinate_slice_values S α 0) - β) := by
      linarith
    simpa [dotProduct_last_coordinate_lifting_coeffs, hxlast1] using hbound

private lemma binaryFinite75 :
    Set.Finite
      (zero_one_points
        (Nat.le_refl (n + 1))
        (Set.univ : Set (Fin (n + 1) → ℝ))) := by
  let binaryBox : Set (Fin (n + 1) → ℝ) :=
    {x | ∀ i : Fin (n + 1), x i ∈ ({(0 : ℝ), 1} : Set ℝ)}
  have hbinaryBoxFinite : binaryBox.Finite := by
    -- Enumerate the two coordinate choices independently.
    simpa [binaryBox, Set.pi] using
      (Set.Finite.pi' (t := fun _ : Fin (n + 1) ↦ ({(0 : ℝ), 1} : Set ℝ))
        fun _ ↦ by simp)
  -- Rephrase `zero_one_points` as the coordinatewise `{0, 1}` box.
  refine hbinaryBoxFinite.subset ?_
  intro x hx
  rw [mem_zero_one_points_univ_iff] at hx
  intro i
  specialize hx i
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx

/-- Helper for Proposition 7.2: the partial objective attains its maximum on the nonempty
`x_last = 0` slice of a binary set. -/
private lemma zeroMaximum75
    (S : Set (Fin (n + 1) → ℝ))
    (α : Fin n → ℝ)
    (hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hzero_slice_nonempty :
      Set.Nonempty (S ∩ last_coordinate_eq_set n 0)) :
    IsGreatest
      (last_coordinate_slice_values S α 0)
      (sSup (last_coordinate_slice_values S α 0)) := by
  have hSfinite : S.Finite := binaryFinite75.subset hS_binary
  have hzeroSliceFinite : (S ∩ last_coordinate_eq_set n 0).Finite := by
    -- The relevant slice is a subset of the finite binary set `S`.
    refine hSfinite.subset ?_
    intro x hx
    exact hx.1
  have hvaluesFinite : (last_coordinate_slice_values S α 0).Finite := by
    -- The slice-value set is the image of the finite slice under the partial objective.
    simpa [last_coordinate_slice_values] using hzeroSliceFinite.image (partial_lifting_value α)
  have hvaluesNonempty : (last_coordinate_slice_values S α 0).Nonempty := by
    rcases hzero_slice_nonempty with ⟨x, hx⟩
    refine ⟨partial_lifting_value α x, ?_⟩
    exact mem_last_coordinate_slice_values_iff.mpr
      ⟨x, hx.1, mem_last_coordinate_eq_set_iff.mp hx.2, rfl⟩
  -- Finite nonempty subsets of `ℝ` contain their supremum.
  refine ⟨hvaluesNonempty.csSup_mem hvaluesFinite, ?_⟩
  intro t ht
  exact le_csSup hvaluesFinite.bddAbove ht


/-- In the convention αx + γ(1-x_last) ≤ β the largest coefficient is β-M.
The coefficient of x_last alone after expansion is M-β. -/
theorem binary_one_slice_lifting_maximal (S : Set (Fin (n + 1) → ℝ)) (α : Fin n → ℝ) (β : ℝ)
    (hS : S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hv : is_valid_inequality (S ∩ last_coordinate_eq_set n 1) (Fin.snoc α 0) β)
    (hne : (S ∩ last_coordinate_eq_set n 0).Nonempty) :
    IsGreatest {γ : ℝ | is_valid_inequality (convexHull ℝ S) (Fin.snoc α (-γ)) (β - γ)}
      (β - sSup (last_coordinate_slice_values S α 0)) := by
  have hm := zeroMaximum75 S α hS hne
  constructor
  · change is_valid_inequality _ _ _
    rw [neg_sub, sub_eq_add_neg β (β - _), neg_sub]
    exact binary_last_coordinate_lifting_from_one_slice_valid S α β hS hv hm
  · intro γ hγ
    obtain ⟨x,hx,h0,he⟩ := mem_last_coordinate_slice_values_iff.mp hm.1
    have h : Fin.snoc α (-γ) ⬝ᵥ x ≤ β - γ := hγ (subset_convexHull ℝ S hx)
    simp [dotProduct_last_coordinate_lifting_coeffs,h0] at h
    linarith

theorem binary_one_slice_lifting_dimension (S : Set (Fin (n + 1) → ℝ)) (α : Fin n → ℝ) (β : ℝ)
    (hS : S ⊆ zero_one_points (Nat.le_refl (n + 1)) Set.univ)
    (hv : is_valid_inequality (S ∩ last_coordinate_eq_set n 1) (Fin.snoc α 0) β)
    (hne : (S ∩ last_coordinate_eq_set n 0).Nonempty)
    (hf : (face_set (convexHull ℝ S ∩ last_coordinate_eq_set n 1) (Fin.snoc α 0) β).Nonempty) :
    let c := sSup (last_coordinate_slice_values S α 0) - β
    let F := face_set (convexHull ℝ S) (Fin.snoc α c) (β+c)
    let G := face_set (convexHull ℝ S ∩ last_coordinate_eq_set n 1) (Fin.snoc α 0) β
    IsExposed ℝ (convexHull ℝ S) F ∧
      Module.finrank ℝ (affineSpan ℝ G).direction + 1 ≤ Module.finrank ℝ (affineSpan ℝ F).direction := by
  intro c F G
  have hm := zeroMaximum75 S α hS hne
  refine ⟨isExposed_face_set_of_valid_inequality
    (binary_last_coordinate_lifting_from_one_slice_valid S α β hS hv hm), ?_⟩
  have hsub : G ⊆ F := by
    intro x hx
    obtain ⟨⟨hh,h1⟩,he⟩ := mem_face_set_iff.mp hx
    refine mem_face_set_iff.mpr ⟨hh,?_⟩
    simp [dotProduct_last_coordinate_lifting_coeffs,mem_last_coordinate_eq_set_iff.mp h1] at he ⊢
    rw [he]
  have hplane : G ⊆ {x | Pi.single (Fin.last n) (1 : ℝ) ⬝ᵥ x = 1} := by
    intro x hx
    have h := mem_last_coordinate_eq_set_iff.mp (mem_face_set_iff.mp hx).1.2
    simp [dotProduct, Pi.single_apply,h]
  obtain ⟨x,hx,h0,he⟩ := mem_last_coordinate_slice_values_iff.mp hm.1
  have ht : x ∈ F := by
    refine mem_face_set_iff.mpr ⟨subset_convexHull ℝ S hx,?_⟩
    simp [dotProduct_last_coordinate_lifting_coeffs,h0,c]
    linarith
  have hlt : affineSpan ℝ G < affineSpan ℝ F := by
    refine SetLike.lt_iff_le_and_exists.mpr
      ⟨affineSpan_mono ℝ hsub,x,subset_affineSpan ℝ F ht,?_⟩
    intro h
    have h1 := affineSpan_subset_hyperplane_of_subset hplane h
    simp [dotProduct, Pi.single_apply,h0] at h1
  obtain ⟨z,hz⟩ := hf
  exact Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hlt
    ⟨z,subset_affineSpan ℝ G hz⟩)

end Exercise75
