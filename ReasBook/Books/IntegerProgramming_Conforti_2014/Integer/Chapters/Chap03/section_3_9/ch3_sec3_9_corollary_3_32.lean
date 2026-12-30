/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_9.ch3_sec3_9_theorem_3_30

open scoped Matrix

-- Domain sampling for this corollary:
-- * primary domain: minimal mixed equality/inequality representations of polyhedra in `ℝ^n`
-- * source-facing owner: `mixed_constraint_polyhedron`
-- * core/canonical owner: `is_minimal_representation`
-- * exact canonical recall for parts (1) and (3):
--   `is_minimal_representation.full_row_rank`,
--   `minimal_representation_facet_rows_count`
-- * sampled bridge API for part (2): `minimal_representation_eq_rows_count`
-- * primitive data: the mixed system matrices and right-hand sides
-- * derived API: the rank and facet-count consequences for its solution polyhedron

section Corollary_3_32

variable {n meq mineq : ℕ}
variable
  (Aeq : Matrix (Fin meq) (Fin n) ℝ)
  (beq : Fin meq → ℝ)
  (Aineq : Matrix (Fin mineq) (Fin n) ℝ)
  (bineq : Fin mineq → ℝ)

local notation "P" => mixed_constraint_polyhedron Aineq bineq Aeq beq

/- Corollary 3.32 (1): if the mixed system `Aeq *ᵥ x = beq`, `Aineq *ᵥ x ≤ bineq` is a minimal
representation of its solution polyhedron, then `Aeq` has full row rank. This is the owner field
`is_minimal_representation.full_row_rank`. -/
recall is_minimal_representation.full_row_rank

/-- Corollary 3.32 (2): if the mixed system `Aeq *ᵥ x = beq`, `Aineq *ᵥ x ≤ bineq` is a minimal
representation of its nonempty solution polyhedron `P`, then `rank Aeq = n - dim P`, where
`dim P` is the affine dimension of `P`. -/
theorem minimal_representation_solution_set_rank_eq_ambient_sub_polyhedron_dim
    (hP_nonempty : Set.Nonempty P)
    (hmin : is_minimal_representation P Aeq beq Aineq bineq) :
    Aeq.rank =
      n - Module.finrank ℝ (affineSpan ℝ P).direction := by
  calc
    Aeq.rank = meq := hmin.full_row_rank
    _ = n - Module.finrank ℝ (affineSpan ℝ P).direction :=
      minimal_representation_eq_rows_count P Aeq beq Aineq bineq hP_nonempty hmin

/- Corollary 3.32 (3): if the mixed system `Aeq *ᵥ x = beq`, `Aineq *ᵥ x ≤ bineq` is a minimal
representation of its solution polyhedron `P`, then the inequality subsystem has as many rows as
`P` has facets. This is the canonical theorem `minimal_representation_facet_rows_count`. -/
recall minimal_representation_facet_rows_count

/-- In any mixed description, every facet is cut out by at least one inequality
row. Among the positive terms of a Farkas certificate, choose a row slack at
a point outside the facet. Its proper face contains the facet and must equal it. -/
theorem mixed_facet_is_row_face {F : Set (Fin n → ℝ)} (hF : is_facet P F) :
    ∃ i, F = face_set P (Aineq i) (bineq i) := by
  obtain ⟨hexp, hne, hsub⟩ := hF.isProper
  obtain ⟨c, δ, hvalid, hface⟩ := hexp.exists_eq_face_set_of_nonempty hne
  obtain ⟨x, hx, hxF⟩ := Set.exists_of_ssubset hsub
  obtain ⟨u, v, hu, hrow, hδ⟩ :=
    (valid_inequality_iff_exists_mixed_row_multiplier Aineq bineq Aeq beq c δ
      ⟨x, hx⟩).mp hvalid
  have heval (y) (hy : y ∈ P) :
      u ⬝ᵥ (Aineq *ᵥ y) + v ⬝ᵥ beq = c ⬝ᵥ y := by
    rw [← hy.2, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← add_dotProduct, hrow]
  have htight (y) (hyF : y ∈ F) : u ⬝ᵥ (Aineq *ᵥ y) = u ⬝ᵥ bineq := by
    obtain ⟨hy, hyδ⟩ := mem_face_set_iff.mp (hface ▸ hyF : y ∈ face_set P c δ)
    have hle := dotProduct_le_dotProduct_of_nonneg_left hy.1 hu
    linarith [heval y hy]
  have hxlt : c ⬝ᵥ x < δ :=
    lt_of_le_of_ne (hvalid hx) fun he ↦ hxF (hface.symm ▸ mem_face_set_iff.mpr ⟨hx, he⟩)
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀δ := (mem_face_set_iff.mp (hface ▸ hy₀ : y₀ ∈ face_set P c δ)).2
  have hsum : 0 < ∑ i, u i * (bineq i - (Aineq *ᵥ x) i) := by
    change 0 < u ⬝ᵥ (bineq - Aineq *ᵥ x)
    rw [dotProduct_sub]
    linarith [heval x hx, heval y₀ (hsub.1 hy₀), htight y₀ hy₀]
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (hu j) (sub_nonneg.mpr (hx.1 j)))).mp hsum
  have hui : 0 < u i := lt_of_le_of_ne (hu i)
    (Ne.symm (mul_ne_zero_iff.mp hi.ne').1)
  have hsubi : F ⊆ face_set P (Aineq i) (bineq i) := by
    intro y hy
    have hyp := hsub.1 hy
    refine mem_face_set_iff.mpr ⟨hyp, ?_⟩
    apply eq_of_positive_dotProduct_sub_eq_zero u (Aineq *ᵥ y) bineq hu hyp.1 _ hui
    change u ⬝ᵥ (bineq - Aineq *ᵥ y) = 0
    rw [dotProduct_sub, htight y hy, sub_self]
  refine ⟨i, (hF.maximal _ ?_ hsubi).symm⟩
  refine ⟨isExposed_face_set_of_valid_inequality (fun _ hy ↦ hy.1 i), ⟨y₀, hsubi hy₀⟩,
    fun _ hy ↦ (mem_face_set_iff.mp hy).1, ?_⟩
  intro h
  have he : (Aineq *ᵥ x) i = bineq i := (mem_face_set_iff.mp (h hx)).2
  simp [he] at hi

/-- The rank equality forces the equation solution space, already containing P,
to have exactly the direction and dimension of its affine hull. -/
lemma mixed_affine_hull_of_rank (hne : Set.Nonempty P)
    (hr : Aeq.rank = n - Module.finrank ℝ (affineSpan ℝ P).direction) :
    (affineSpan ℝ P : Set (Fin n → ℝ)) = {x | Aeq *ᵥ x = beq} := by
  obtain ⟨x, hx⟩ := hne
  let E := AffineSubspace.mk' x Aeq.mulVecLin.ker
  have hE : (E : Set (Fin n → ℝ)) = {y | Aeq *ᵥ y = beq} := by
    ext y
    simp [E, AffineSubspace.mem_mk', LinearMap.mem_ker, Matrix.mulVec_sub, hx.2, sub_eq_zero]
  have hle : affineSpan ℝ P ≤ E := by
    apply affineSpan_le.mpr
    rw [hE]
    exact fun _ hy ↦ hy.2
  have heq : (affineSpan ℝ P).direction = E.direction := by
    apply Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle)
    rw [show E.direction = Aeq.mulVecLin.ker from AffineSubspace.direction_mk' _ _]
    have hker : Module.finrank ℝ (LinearMap.ker Aeq.mulVecLin) = n - Aeq.rank := by
      simpa using finrank_matrix_kernel_eq_card_sub_rank Aeq
    omega
  rw [AffineSubspace.eq_of_direction_eq_of_nonempty_of_le heq
    ⟨x, subset_affineSpan ℝ P hx⟩ hle, hE]

/-- Corollary 3.32. The three numerical conditions characterize minimality. -/
theorem minimal_representation_iff_rank_and_facet_count (hne : Set.Nonempty P) :
    is_minimal_representation P Aeq beq Aineq bineq ↔
      Aeq.rank = meq ∧
      Aeq.rank = n - Module.finrank ℝ (affineSpan ℝ P).direction ∧
      mineq = {F : Set (Fin n → ℝ) | is_facet P F}.ncard := by
  classical
  constructor
  · exact fun h ↦ ⟨h.full_row_rank,
      minimal_representation_solution_set_rank_eq_ambient_sub_polyhedron_dim
        Aeq beq Aineq bineq hne h,
      minimal_representation_facet_rows_count P Aeq beq Aineq bineq h⟩
  rintro ⟨hfull, hr, hcount⟩
  let facets := {F : Set (Fin n → ℝ) | is_facet P F}
  let f := fun i ↦ face_set P (Aineq i) (bineq i)
  have hs : facets ⊆ Set.range f := by
    intro F hF
    obtain ⟨i, hi⟩ := mixed_facet_is_row_face Aeq beq Aineq bineq hF
    exact ⟨i, hi.symm⟩
  haveI : Fintype facets := ((Set.finite_range f).subset hs).fintype
  have hchoose (F : facets) : ∃ i, f i = F.val := hs F.property
  choose g hg using hchoose
  have hgBij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, ?_⟩
    · intro F F' h
      exact Subtype.ext ((hg F).symm.trans ((congrArg f h).trans (hg F')))
    · rw [Fintype.card_fin, hcount]
      exact (Nat.card_eq_fintype_card (α := facets)).symm
  refine ⟨rfl, mixed_affine_hull_of_rank Aeq beq Aineq bineq hne hr, hfull, ?_, ?_⟩
  · intro i
    obtain ⟨F, rfl⟩ := hgBij.2 i
    change is_facet P (f (g F))
    rw [hg]
    exact F.property
  · intro F hF
    refine ⟨g ⟨F, hF⟩, (hg ⟨F, hF⟩).symm, ?_⟩
    intro i hi
    obtain ⟨F', rfl⟩ := hgBij.2 i
    exact congrArg g (Subtype.ext ((hg F').symm.trans hi.symm))

end Corollary_3_32
