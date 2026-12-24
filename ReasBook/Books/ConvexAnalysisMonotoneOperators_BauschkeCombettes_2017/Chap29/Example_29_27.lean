/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Example_29_28

noncomputable section

open ERealFunction
open scoped InnerProductSpace

section

variable {N : ℕ}

section

variable (N) (hN : 0 < N)

local notation "Δ" => probabilitySimplex (N := N)
local notation "P_Δ" => P[Δ, isChebyshev_stdSimplex_fin N hN]
local notation "coordinateMax" =>
  Function.toEReal (sum_k_largest_coordinates 1 (Nat.succ_le_of_lt hN))
local notation "hcoordinateMax" =>
  sum_k_largest_coordinates_one_toEReal_mem_gammaZero (Nat.succ_le_of_lt hN)

/-- Example 29.27 (Probability simplex): if `Δ = stdSimplex ℝ (Fin N)` and
`coordinateMax = Function.toEReal (sum_k_largest_coordinates 1 (Nat.succ_le_of_lt hN))`, then
the metric projection onto `Δ` is given pointwise by `P_Δ x = x - Prox_coordinateMax x`. This
uses the Chapter 24 coordinate-max owner directly instead of a duplicate local wrapper. -/
theorem projectionPoint_stdSimplex_eq_sub_prox_coordinateMax
    (x : EuclideanSpace ℝ (Fin N)) :
    P_Δ x = x - Prox[coordinateMax, hcoordinateMax] x := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨p, hp⟩ : ∃ p, p = P_Δ x := ⟨_, rfl⟩
  have hconv : Convex ℝ (probabilitySimplex (N := N)) := by
    simpa [probabilitySimplex] using
      (convex_stdSimplex ℝ (Fin N)).linear_preimage
        (EuclideanSpace.equiv (Fin N) ℝ).toLinearMap
  obtain ⟨hpΔ, hvar⟩ := (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos
    (isChebyshev_stdSimplex_fin N hN) hconv).1 hp
  obtain ⟨hp0, hp1⟩ := mem_probabilitySimplex.1 hpΔ
  -- `⟪·, p⟫` is below the maximum coordinate, because `p` is a convex weight vector.
  have hsupport : ∀ y : EuclideanSpace ℝ (Fin N), ⟪y, p⟫_ℝ ≤ ⨆ i, y i := fun y ↦ by
    calc ⟪y, p⟫_ℝ = ∑ i, p i * y i := by simp [PiLp.inner_apply]
      _ ≤ ∑ i, p i * ⨆ j, y j := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (le_ciSup (f := fun j : Fin N ↦ y j) (Set.finite_range _).bddAbove i) (hp0 i)
      _ = ⨆ j, y j := by rw [← Finset.sum_mul, hp1, one_mul]
  -- At `x - p` the maximum is attained, by the variational inequality at the vertices.
  have hattain : ⨆ i, (x - p) i ≤ ⟪x - p, p⟫_ℝ := by
    refine ciSup_le fun i ↦ ?_
    have hvertex : EuclideanSpace.single i (1 : ℝ) ∈ probabilitySimplex (N := N) := by
      refine mem_probabilitySimplex.2 ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · simp
    have h := hvar _ hvertex
    rw [inner_sub_left, EuclideanSpace.inner_single_left, real_inner_comm, map_one, one_mul] at h
    linarith
  have hprox : x - p = Prox[coordinateMax, hcoordinateMax] x := by
    refine (eq_proximityOperator_iff_sub_mem_subdifferential hcoordinateMax x (x - p)).2 ?_
    rw [sub_sub_cancel, mem_subdifferential_iff]
    intro y
    have hreal : ⟪y - (x - p), p⟫_ℝ + ⨆ i, (x - p) i ≤ ⨆ i, y i := by
      rw [inner_sub_left]
      linarith [hsupport y]
    change (⟪y - (x - p), p⟫_ℝ : EReal) +
      ((sum_k_largest_coordinates 1 (Nat.succ_le_of_lt hN) (x - p) : ℝ) : EReal) ≤
        ((sum_k_largest_coordinates 1 (Nat.succ_le_of_lt hN) y : ℝ) : EReal)
    rw [sum_k_largest_coordinates_one_eq_iSup, sum_k_largest_coordinates_one_eq_iSup]
    exact_mod_cast hreal
  rw [← hprox, ← hp, sub_sub_cancel]

end

end
