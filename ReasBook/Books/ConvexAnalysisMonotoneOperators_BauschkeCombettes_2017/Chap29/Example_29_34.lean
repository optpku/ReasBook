/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Example_29_28

open scoped BigOperators EuclideanSpace InnerProductSpace Pointwise

noncomputable section

section

variable {N : ℕ}

/-- The shift function `t ↦ ∑ i, max {x i + t, 0}` used in the simplex projection formula. -/
def simplexProjectionShiftFunction (x : EuclideanSpace ℝ (Fin N)) : ℝ → ℝ :=
  fun t ↦ ∑ i, max (x i + t) 0

/-- The coordinatewise clipped vector `(max {x i + s, 0})_i` attached to a shift `s`. -/
def simplexProjectionPositivePart (x : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm <| fun i ↦ max (x i + s) 0

/-- Coordinatewise form of `simplexProjectionPositivePart`. -/
@[simp] theorem simplexProjectionPositivePart_apply
    (x : EuclideanSpace ℝ (Fin N)) (s : ℝ) (i : Fin N) :
    simplexProjectionPositivePart x s i = max (x i + s) 0 := by
  simp [simplexProjectionPositivePart]

/-- The source simplex `{ξ ∈ ℝ^N | (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i = β}`. -/
def nonnegativeCoordinateSimplex (β : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {ξ | (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i = β}

/-- Membership in the source simplex is the coordinatewise nonnegativity and mass constraint. -/
@[simp] theorem mem_nonnegativeCoordinateSimplex {β : ℝ} {ξ : EuclideanSpace ℝ (Fin N)} :
    ξ ∈ nonnegativeCoordinateSimplex β ↔ (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i = β :=
  Iff.rfl

/-- For positive mass `β`, the Euclidean-space coordinates of the source simplex are exactly the
scaled standard simplex. -/
theorem mem_nonnegativeCoordinateSimplex_iff_mem_smul_stdSimplex {β : ℝ} (hβ : 0 < β)
    {ξ : EuclideanSpace ℝ (Fin N)} :
    ξ ∈ nonnegativeCoordinateSimplex β ↔
      EuclideanSpace.equiv (Fin N) ℝ ξ ∈
        β • (stdSimplex ℝ (Fin N) : Set (Fin N → ℝ)) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hβ.ne', mem_nonnegativeCoordinateSimplex]
  change _ ↔ (∀ i, 0 ≤ β⁻¹ * ξ i) ∧ ∑ i, β⁻¹ * ξ i = 1
  rw [← Finset.mul_sum, inv_mul_eq_one₀ hβ.ne']
  exact ⟨fun h ↦ ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hβ.le) (h.1 i), h.2.symm⟩,
    fun h ↦ ⟨fun i ↦ nonneg_of_mul_nonneg_right (h.1 i) (inv_pos.2 hβ), h.2.symm⟩⟩

/-- Helper for Example 29.34: the nonnegative coordinate simplex is convex. -/
private lemma convex_nonnegativeCoordinateSimplex (β : ℝ) :
    Convex ℝ (nonnegativeCoordinateSimplex β : Set (EuclideanSpace ℝ (Fin N))) := by
  intro ξ hξ ζ hζ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hξ.1 i)) (mul_nonneg hb (hζ.1 i)), ?_⟩
  change ∑ i, (a * ξ i + b * ζ i) = β
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hξ.2, hζ.2, ← add_mul, hab,
    one_mul]

/-- The nonnegative coordinate simplex of mass `β` is Chebyshev when `N` and `β` are positive. -/
theorem isChebyshev_nonnegativeCoordinateSimplex (hN : 0 < N) (β : ℝ) (hβ : 0 < β) :
    IsChebyshev (nonnegativeCoordinateSimplex β : Set (EuclideanSpace ℝ (Fin N))) := by
  refine isChebyshev_of_nonempty_isClosed_convex
    ⟨EuclideanSpace.single ⟨0, hN⟩ β, fun i ↦ ?_, ?_⟩ ?_ (convex_nonnegativeCoordinateSimplex β)
  · by_cases hi : i = ⟨0, hN⟩ <;> simp [hi, hβ.le]
  · simp
  · have h₁ : IsClosed {ξ : EuclideanSpace ℝ (Fin N) | ∀ i, 0 ≤ ξ i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)
    have h₂ : IsClosed {ξ : EuclideanSpace ℝ (Fin N) | ∑ i, ξ i = β} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h₁.inter h₂

/-- Example 29.34 (1): for `x ∈ ℝ^N`, the shift function
`t ↦ ∑ i, max {x i + t, 0}` is continuous. -/
theorem continuous_simplexProjectionShiftFunction (x : EuclideanSpace ℝ (Fin N)) :
    Continuous (simplexProjectionShiftFunction x) := by
  unfold simplexProjectionShiftFunction
  fun_prop

/-- Example 29.34 (2): for `x ∈ ℝ^N`, the shift function
`t ↦ ∑ i, max {x i + t, 0}` is increasing. -/
theorem monotone_simplexProjectionShiftFunction (x : EuclideanSpace ℝ (Fin N)) :
    Monotone (simplexProjectionShiftFunction x) :=
  fun _ _ hst ↦ Finset.sum_le_sum fun _ _ ↦ max_le_max (add_le_add_right hst _) le_rfl

section

variable (hN : 0 < N) (β : ℝ) (hβ : 0 < β)

local notation "Cβ" => (nonnegativeCoordinateSimplex β : Set (EuclideanSpace ℝ (Fin N)))
local notation "coordinateMax" =>
  sum_k_largest_coordinates 1 (Nat.succ_le_of_lt hN)

include hN hβ in
/-- Example 29.34 (3): if `N` is positive and `β ∈ ℝ_{++}`, then for every `x ∈ ℝ^N` there exists
a unique real `s` such that `∑ i, max {x i + s, 0} = β`. -/
theorem existsUnique_simplexProjectionShift_eq
    (x : EuclideanSpace ℝ (Fin N)) :
    ∃! s : ℝ, simplexProjectionShiftFunction x s = β := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨s, hs⟩ : ∃ s, simplexProjectionShiftFunction x s = β := by
    refine mem_range_of_exists_le_of_exists_ge (continuous_simplexProjectionShiftFunction x)
      ⟨-⨆ i, x i, ?_⟩ ⟨β - x ⟨0, hN⟩, ?_⟩
    · have hzero : simplexProjectionShiftFunction x (-⨆ i, x i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ max_eq_right (by
          have := le_ciSup (f := fun j : Fin N ↦ x j) (Set.finite_range _).bddAbove i
          linarith)
      rw [hzero]
      exact hβ.le
    · calc β = max (x ⟨0, hN⟩ + (β - x ⟨0, hN⟩)) 0 := by rw [add_sub_cancel, max_eq_left hβ.le]
        _ ≤ ∑ i, max (x i + (β - x ⟨0, hN⟩)) 0 :=
          Finset.single_le_sum (f := fun i ↦ max (x i + (β - x ⟨0, hN⟩)) 0)
            (fun i _ ↦ le_max_right _ _) (Finset.mem_univ _)
  -- Where the value is `β > 0`, some summand is active, so the function increases strictly.
  have hstrict : ∀ {a b : ℝ}, simplexProjectionShiftFunction x a = β → a < b →
      simplexProjectionShiftFunction x a < simplexProjectionShiftFunction x b := by
    intro a b ha hab
    obtain ⟨i, hi⟩ : ∃ i, 0 < x i + a := by
      by_contra! h
      have hzero : simplexProjectionShiftFunction x a = 0 :=
        Finset.sum_eq_zero fun i _ ↦ max_eq_right (h i)
      linarith
    refine Finset.sum_lt_sum (fun j _ ↦ max_le_max (by linarith) le_rfl)
      ⟨i, Finset.mem_univ i, ?_⟩
    rw [max_eq_left hi.le]
    exact lt_max_of_lt_left (by linarith)
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t s with h | h | h
  · exact absurd (hstrict ht h) (by rw [ht, hs]; exact lt_irrefl _)
  · exact h
  · exact absurd (hstrict hs h) (by rw [ht, hs]; exact lt_irrefl _)

/-- Example 29.34 (4): if `C = {ξ ∈ ℝ^N | (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i = β}` and if `s` satisfies
`∑ i, max {x i + s, 0} = β`, then the metric projection of `x` onto `C` is the clipped vector
`(max {x i + s, 0})_i`. -/
theorem projectionPoint_nonnegativeCoordinateSimplex_eq_simplexProjectionPositivePart_of_shift_eq
    (x : EuclideanSpace ℝ (Fin N)) {s : ℝ}
    (hs : simplexProjectionShiftFunction x s = β) :
    P[Cβ, isChebyshev_nonnegativeCoordinateSimplex hN β hβ] x =
      simplexProjectionPositivePart x s := by
  have hp : simplexProjectionPositivePart x s ∈ Cβ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [simplexProjectionPositivePart_apply]
      exact le_max_right _ _
    · exact (Finset.sum_congr rfl fun i _ ↦ simplexProjectionPositivePart_apply x s i).trans hs
  refine ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos
    (isChebyshev_nonnegativeCoordinateSimplex hN β hβ)
      (convex_nonnegativeCoordinateSimplex β)).2 ⟨hp, fun y hy ↦ ?_⟩).symm
  -- In every coordinate the residual is at most `-s` on the support of the difference.
  have hterm : ∀ i, (x i - simplexProjectionPositivePart x s i) *
      (y i - simplexProjectionPositivePart x s i) ≤
        -s * (y i - simplexProjectionPositivePart x s i) := by
    intro i
    rw [simplexProjectionPositivePart_apply]
    rcases le_total 0 (x i + s) with h | h
    · rw [max_eq_left h]
      apply le_of_eq
      ring
    · rw [max_eq_right h]
      nlinarith [hy.1 i]
  calc ⟪y - simplexProjectionPositivePart x s, x - simplexProjectionPositivePart x s⟫_ℝ
      = ∑ i, (x i - simplexProjectionPositivePart x s i) *
          (y i - simplexProjectionPositivePart x s i) := by
        simp only [PiLp.inner_apply, PiLp.sub_apply]
        rfl
    _ ≤ ∑ i, -s * (y i - simplexProjectionPositivePart x s i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hy.2, hp.2, sub_self, mul_zero]

include hβ in
/-- Example 29.34 (5): if `s` satisfies `∑ i, max {x i + s, 0} = β` and
`coordinateMax = sum_k_largest_coordinates 1 (Nat.succ_le_of_lt hN)`, so that
`coordinateMax x = max_i x i`, then `s ∈ ]-coordinateMax x, β - coordinateMax x]`. -/
theorem simplexProjectionShift_mem_Ioc_coordinateMax_of_shift_eq
    (x : EuclideanSpace ℝ (Fin N)) {s : ℝ}
    (hs : simplexProjectionShiftFunction x s = β) :
    s ∈ Set.Ioc (-coordinateMax x) (β - coordinateMax x) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [ERealFunction.sum_k_largest_coordinates_one_eq_iSup]
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin N ↦ x i)
  constructor
  · -- Otherwise every summand vanishes.
    by_contra! h
    have hzero : simplexProjectionShiftFunction x s = 0 :=
      Finset.sum_eq_zero fun i _ ↦ max_eq_right (by
        have := le_ciSup (f := fun j : Fin N ↦ x j) (Set.finite_range _).bddAbove i
        linarith)
    linarith
  · have hle : max (x j + s) 0 ≤ ∑ i, max (x i + s) 0 :=
      Finset.single_le_sum (f := fun i ↦ max (x i + s) 0) (fun i _ ↦ le_max_right _ _)
        (Finset.mem_univ j)
    have hsum : ∑ i, max (x i + s) 0 = β := hs
    have := le_max_left (x j + s) 0
    rw [← hj]
    linarith

end

end

end
