/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Example_6_43

open scoped BigOperators InnerProductSpace Pointwise Set SetValuedOperator

universe u

noncomputable section

section Proposition264DiagonalGeometry

variable {m : ℕ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "ProductSpace" => lp (fun _ : Fin m ↦ H) 2

/-- The coordinate projection from the `m`-fold Hilbert direct sum to its `i`-th factor. -/
def coordinateCLM (i : Fin m) : ProductSpace →L[ℝ] H where
  toLinearMap :=
    { toFun := fun z ↦ z i
      map_add' := by
        intro z w
        rfl
      map_smul' := by
        intro a z
        rfl }
  cont := by
    refine (LipschitzWith.mk_one ?_).continuous
    intro z w
    simpa [dist_eq_norm] using
      (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (z - w) i)

@[simp] theorem coordinateCLM_apply (i : Fin m) (z : ProductSpace) :
    coordinateCLM i z = z i :=
  rfl

/-- Helper for Proposition 26.4: package a coordinate family as a point of the finite Hilbert
product `ProductSpace`. -/
def lpFamily (w : Fin m → H) : ProductSpace :=
  (lpPiLpₗᵢ (fun _ : Fin m ↦ H) ℝ).symm (WithLp.toLp 2 w)

/-- The constant family `(x, ..., x)` in the `m`-fold Hilbert direct sum. -/
def diagonalPoint (x : H) : ProductSpace :=
  lpFamily (fun _ : Fin m ↦ x)

/-- Helper for Proposition 26.4: the coordinates of `lpFamily w` are exactly `w`. -/
@[simp] theorem lpFamily_apply (w : Fin m → H) (i : Fin m) :
    lpFamily w i = w i := by
  -- Unfold the canonical `lp`/`PiLp` bridge once so later coordinate computations are stable.
  change (((lpPiLpₗᵢ (fun _ : Fin m ↦ H) ℝ).symm (WithLp.toLp 2 w) : Fin m → H) i = w i)
  rw [coe_lpPiLpₗᵢ_symm]

/-- Every coordinate of `diagonalPoint x` is `x`. -/
@[simp] theorem diagonalPoint_apply (x : H) (i : Fin m) :
    diagonalPoint x i = x := by
  -- The diagonal point is the constant `lp` family.
  simp [diagonalPoint]

/-- Helper for Proposition 26.4: summing the coordinates of `lpFamily w` recovers the finite sum
of the family `w`. -/
@[simp] theorem sum_lpFamily (w : Fin m → H) :
    ∑ i : Fin m, lpFamily w i = ∑ i : Fin m, w i := by
  -- The coordinate formula for `lpFamily` reduces the sum immediately.
  simp

/-- The diagonal submodule of the `m`-fold Hilbert direct sum consists of the constant families. -/
def diagonalSubmodule : Submodule ℝ ProductSpace where
  carrier := {x | ∀ i j : Fin m, x i = x j}
  zero_mem' := by
    intro i j
    rfl
  add_mem' := by
    intro x y hx hy i j
    calc
      (x + y) i = x i + y i := rfl
      _ = x j + y j := by rw [hx i j, hy i j]
      _ = (x + y) j := rfl
  smul_mem' := by
    intro a x hx i j
    calc
      (a • x) i = a • x i := rfl
      _ = a • x j := by rw [hx i j]
      _ = (a • x) j := rfl

local notation "DiagonalSet" =>
  (((diagonalSubmodule : Submodule ℝ ProductSpace) : Set ProductSpace))

/-- Membership in `diagonalSubmodule` is equivalent to pairwise coordinate equality. -/
theorem mem_diagonalSubmodule_iff (x : ProductSpace) :
    x ∈ (diagonalSubmodule : Submodule ℝ ProductSpace) ↔ ∀ i j : Fin m, x i = x j :=
  Iff.rfl

/-- Helper for Proposition 26.4: every diagonal point belongs to the diagonal submodule. -/
@[simp] theorem diagonalPoint_mem_diagonalSubmodule (x : H) :
    diagonalPoint x ∈ (diagonalSubmodule : Submodule ℝ ProductSpace) := by
  -- A constant family has equal coordinates by construction.
  rw [mem_diagonalSubmodule_iff]
  intro i j
  simp

/- The next two additive helper lemmas only use the additive structure on `H`, so we omit the
ambient inner-product instance to avoid unused-section-variable warnings. -/
omit [InnerProductSpace ℝ H] in
/-- The coordinate sum of the zero family is `0`. -/
private theorem sum_eq_zero_zero_family :
    (∑ i, (0 : ProductSpace) i) = (0 : H) := by
  -- The finite coordinate sum of the zero family is zero.
  change ∑ i : Fin m, (0 : H) = 0
  simp

omit [InnerProductSpace ℝ H] in
/-- Adding two zero-coordinate-sum families preserves the zero coordinate sum. -/
private theorem sum_eq_zero_add
    {u v : ProductSpace} (hu : (∑ i, u i) = (0 : H)) (hv : (∑ i, v i) = (0 : H)) :
    (∑ i, (u + v) i) = (0 : H) := by
  -- Coordinate sums turn pointwise addition into addition in `H`.
  change ∑ i : Fin m, (u i + v i) = 0
  calc
    ∑ i : Fin m, (u i + v i) = (∑ i : Fin m, u i) + ∑ i : Fin m, v i := by
      rw [Finset.sum_add_distrib]
    _ = 0 := by
      simp [hu, hv]

/-- Scalar multiples preserve the zero coordinate sum. -/
private theorem sum_eq_zero_smul
    (a : ℝ) {u : ProductSpace} (hu : (∑ i, u i) = (0 : H)) :
    (∑ i, (a • u) i) = (0 : H) := by
  -- Coordinate sums commute with scalar multiplication.
  change ∑ i : Fin m, a • u i = 0
  calc
    ∑ i : Fin m, a • u i = a • ∑ i : Fin m, u i := by
      rw [Finset.smul_sum]
    _ = 0 := by
      simp [hu]

/-- The sum-zero submodule of the `m`-fold Hilbert direct sum. -/
def sumZeroSubmodule : Submodule ℝ ProductSpace where
  carrier := {u : ProductSpace | ∑ i, u i = 0}
  zero_mem' := sum_eq_zero_zero_family
  add_mem' := by
    intro u v hu hv
    exact sum_eq_zero_add hu hv
  smul_mem' := by
    intro a u hu
    exact sum_eq_zero_smul a hu

/-- Helper for Proposition 26.4: the inner product of `lpFamily w` with `u` is the sum of the
coordinatewise inner products. -/
private theorem inner_lpFamily_eq_sum (w : Fin m → H) (u : ProductSpace) :
    ⟪lpFamily w, u⟫_ℝ = ∑ i : Fin m, ⟪w i, u i⟫_ℝ := by
  calc
    ⟪lpFamily w, u⟫_ℝ
        = ⟪lpPiLpₗᵢ (fun _ : Fin m ↦ H) ℝ (lpFamily w),
            lpPiLpₗᵢ (fun _ : Fin m ↦ H) ℝ u⟫_ℝ := by
          symm
          exact (lpPiLpₗᵢ (fun _ : Fin m ↦ H) ℝ).inner_map_map (lpFamily w) u
    _ = ∑ i : Fin m, ⟪w i, u i⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp [lpFamily, coe_lpPiLpₗᵢ]

/-- Helper for Proposition 26.4: pairing a diagonal point with `u` is the same as pairing `x`
with the coordinate sum of `u`. -/
theorem inner_diagonalPoint_eq_inner_sum (x : H) (u : ProductSpace) :
    ⟪diagonalPoint x, u⟫_ℝ = ⟪x, ∑ i : Fin m, u i⟫_ℝ := by
  -- Rewrite the product-space inner product coordinatewise, then reassemble the sum in `H`.
  calc
    ⟪diagonalPoint x, u⟫_ℝ = ∑ i : Fin m, ⟪x, u i⟫_ℝ := by
      simpa [diagonalPoint] using inner_lpFamily_eq_sum (m := m) (H := H) (fun _ : Fin m ↦ x) u
    _ = ⟪x, ∑ i : Fin m, u i⟫_ℝ := by
      symm
      rw [inner_sum]

/-- Helper for Proposition 26.4: any element of the diagonal submodule is a diagonal point. -/
theorem exists_eq_diagonalPoint_of_mem_diagonalSubmodule
    (z : ProductSpace) (hz : z ∈ (diagonalSubmodule : Submodule ℝ ProductSpace)) :
    ∃ x : H, z = diagonalPoint x := by
  by_cases hm : m = 0
  · -- On `Fin 0`, the whole product space is a subsingleton, so every point is diagonal.
    subst hm
    refine ⟨0, ?_⟩
    exact Subsingleton.elim _ _
  · -- Otherwise pick one coordinate and use diagonality to show all coordinates match it.
    let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    refine ⟨z i0, ?_⟩
    ext i
    have hconst := (mem_diagonalSubmodule_iff z).1 hz i i0
    simpa [diagonalPoint_apply] using hconst

/-- Helper for Proposition 26.4: a vector orthogonal to the diagonal submodule has coordinate sum
`0`. -/
private theorem sum_eq_zero_of_mem_orthogonal_diagonalSubmodule
    (u : ProductSpace)
    (hu : u ∈ (((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ : Submodule ℝ ProductSpace))) :
    ∑ i, u i = (0 : H) := by
  -- Test orthogonality against the diagonal point built from the coordinate sum itself.
  have horth :=
    ((diagonalSubmodule : Submodule ℝ ProductSpace).mem_orthogonal' u).1 hu
      (diagonalPoint (∑ i, u i))
      (diagonalPoint_mem_diagonalSubmodule (m := m) (H := H) (∑ i, u i))
  have horth' : ⟪diagonalPoint (∑ i, u i), u⟫_ℝ = 0 := by
    simpa [real_inner_comm] using horth
  have hself : ⟪∑ i, u i, ∑ i, u i⟫_ℝ = 0 := by
    simpa [inner_diagonalPoint_eq_inner_sum] using horth'
  exact inner_self_eq_zero.mp hself

/-- Helper for Proposition 26.4: a zero coordinate sum forces orthogonality to the diagonal
submodule. -/
private theorem mem_orthogonal_diagonalSubmodule_of_sum_eq_zero
    (u : ProductSpace) (hu : ∑ i, u i = (0 : H)) :
    u ∈ (((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ : Submodule ℝ ProductSpace)) := by
  -- A zero coordinate sum annihilates every diagonal point, hence every element of `D`.
  rw [Submodule.mem_orthogonal']
  intro v hv
  rcases exists_eq_diagonalPoint_of_mem_diagonalSubmodule (m := m) (H := H) v hv with ⟨x, rfl⟩
  have hdiag : ⟪diagonalPoint x, u⟫_ℝ = 0 := by
    rw [inner_diagonalPoint_eq_inner_sum, hu, inner_zero_right]
  simpa [real_inner_comm] using hdiag

/-- Clause (1) of Proposition 26.4: in the `m`-fold Hilbert direct sum, the orthogonal
complement of the diagonal submodule is exactly the submodule of families whose coordinates
sum to `0`. -/
theorem diagonalSubmodule_orthogonal_eq_sumZeroSubmodule :
    (((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ : Submodule ℝ ProductSpace)) =
      sumZeroSubmodule := by
  -- Keep the orthogonal/sum-zero bridge in one support lemma so the operator
  -- endgame never reopens the coordinate inner-product argument.
  ext u
  constructor
  · intro hu
    change ∑ i, u i = (0 : H)
    exact sum_eq_zero_of_mem_orthogonal_diagonalSubmodule (m := m) (H := H) u hu
  · intro hu
    exact mem_orthogonal_diagonalSubmodule_of_sum_eq_zero (m := m) (H := H) u hu

/-- Clause (2) of Proposition 26.4: the normal cone to the diagonal submodule is the
orthogonal-complement fiber when `x` lies on the diagonal and is empty otherwise. -/
theorem normalCone_diagonalSubmodule_eq_orthogonal_or_empty
    (x : ProductSpace) :
    N[DiagonalSet] x =
      (by
        classical
        exact
          if x ∈ (diagonalSubmodule : Submodule ℝ ProductSpace) then
            ((((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ :
                Submodule ℝ ProductSpace) : Set ProductSpace))
          else
            ∅) := by
  classical
  by_cases hx : x ∈ (diagonalSubmodule : Submodule ℝ ProductSpace)
  · -- On the diagonal, invoke the affine-subspace normal-cone formula from Example 6.43.
    rw [if_pos hx]
    have h := normalCone_affineSubspace_eq_direction_orthogonal_of_mem
      ((diagonalSubmodule : Submodule ℝ ProductSpace).toAffineSubspace)
      ((Submodule.mem_toAffineSubspace).2 hx)
    rw [Submodule.toAffineSubspace_direction] at h
    exact h
  · -- Away from the diagonal, the normal cone is empty by definition.
    rw [if_neg hx]
    exact normalCone_affineSubspace_eq_empty_of_not_mem
      ((diagonalSubmodule : Submodule ℝ ProductSpace).toAffineSubspace)
      ((Submodule.mem_toAffineSubspace).not.2 hx)

end Proposition264DiagonalGeometry
