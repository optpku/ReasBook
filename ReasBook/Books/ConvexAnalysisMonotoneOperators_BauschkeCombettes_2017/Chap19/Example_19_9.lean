/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_32
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Example_16_32
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Example_19_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Proposition_19_5

open Set
open scoped InnerProductSpace Pointwise

noncomputable section

universe u v

namespace ERealFunction

section PrimalSolutionsViaDualSolutions

variable {H : Type u} {G : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

variable (K : Set H) (hK_nonempty : K.Nonempty) (hK_closed : IsClosed K)
variable (hK_convex : Convex ℝ K) (hK_cone : IsCone K)
variable (z : H) (r : G) (L : H →L[ℝ] G)

local notation "hK_cheb" =>
  isChebyshev_of_nonempty_isClosed_convex hK_nonempty hK_closed hK_convex

local notation "P_K" => P[K, hK_cheb]
local notation "unitBall" => Metric.closedBall (0 : G) 1
local notation "dualObj" =>
  fun v : G ↦
    ((1 / 2 : ℝ) * Metric.infDist (z - L.adjoint v) (Kᵒ⊖ : Set H) ^ 2 + ⟪v, r⟫_ℝ : ℝ)
local notation "primalObj" =>
  fun x : H ↦ (‖L x - r‖ + (1 / 2 : ℝ) * ‖x - z‖ ^ 2 : ℝ)

/-- Helper for Example 19.9: at the origin, the norm subdifferential is the closed unit ball. -/
lemma subdifferential_norm_zero_eq_closedUnitBall :
    (∂ ((norm : G → ℝ).toEReal)) (0 : G) = Metric.closedBall (0 : G) 1 := by
  -- Example 16.32 evaluates the norm subdifferential explicitly and the origin picks the ball branch.
  simpa using subdifferential_norm_eq_singleton_or_closedBall (x := (0 : G))

/-- Helper for Example 19.9: the norm belongs to `Γ₀(G)`. -/
private lemma norm_toEReal_mem_gammaZero_local :
    ((norm : G → ℝ).toEReal) ∈ Γ₀(G) := by
  rw [mem_gammaZero_iff]
  refine ⟨(continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous, ?_, subset_rfl, ?_⟩
  · refine ⟨0, ?_⟩
    simp [Function.effectiveDomain_toEReal]
  · intro x _ y _ a ha0 ha1
    have hnorm : ‖a • x + (1 - a) • y‖ ≤ a * ‖x‖ + (1 - a) * ‖y‖ := by
      simpa [smul_eq_mul] using
        (convexOn_univ_norm.2 (by simp) (by simp) ha0.le (sub_nonneg.mpr ha1.le) (by ring) :
          ‖a • x + (1 - a) • y‖ ≤ a • ‖x‖ + (1 - a) • ‖y‖)
    have h1a : (1 - (a : EReal)) = ((1 - a : ℝ) : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_sub]
    change ((‖a • x + (1 - a) • y‖ : ℝ) : EReal) ≤
      (a : EReal) * ((‖x‖ : ℝ) : EReal) + (1 - (a : EReal)) * ((‖y‖ : ℝ) : EReal)
    rw [h1a, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe hnorm

/-- Helper for Example 19.9: the extended-real norm is positively homogeneous. -/
private lemma norm_toEReal_positivelyHomogeneous_local :
    PositivelyHomogeneous ((norm : G → ℝ).toEReal).asEReal := by
  intro a ha x
  change ((‖a • x‖ : ℝ) : EReal) = a • ((‖x‖ : ℝ) : EReal)
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  change ((a * ‖x‖ : ℝ) : EReal) = (a : EReal) * ((‖x‖ : ℝ) : EReal)
  exact EReal.coe_mul a ‖x‖

/-- Helper for Example 19.9: since `dom ‖·‖ = univ` and `K` is nonempty, `r ∈ sri (L '' K - dom ‖·‖)`. -/
private lemma mem_sri_sub_effectiveDomain_norm_local
    (hK_nonempty : K.Nonempty) (L : H →L[ℝ] G) (r : G) :
    r ∈ sri (L '' K - effectiveDomain ((norm : G → ℝ).toEReal)) := by
  have hsub_univ : L '' K - effectiveDomain ((norm : G → ℝ).toEReal) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    rcases hK_nonempty with ⟨x0, hx0⟩
    refine Set.mem_sub.mpr ⟨L x0, ⟨x0, hx0, rfl⟩, L x0 - y, ?_, by abel⟩
    simp [Function.effectiveDomain_toEReal]
  rw [hsub_univ, Set.mem_strongRelativeInterior_iff]
  refine ⟨Set.mem_univ r, ?_⟩
  have huniv_sub : (Set.univ : Set G) - ({r} : Set G) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    exact Set.mem_sub.mpr ⟨y + r, Set.mem_univ _, r, Set.mem_singleton r, by abel⟩
  rw [huniv_sub]
  have hcone_univ : Set.cone (Set.univ : Set G) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    exact ConvexCone.subset_hull (Set.mem_univ y)
  have hspan_univ : ((Submodule.span ℝ (Set.univ : Set G)).topologicalClosure : Set G) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    exact subset_closure (Submodule.subset_span (Set.mem_univ y))
  rw [hcone_univ, hspan_univ]

include hK_nonempty hK_closed hK_convex hK_cone in
/-- Example 19.9 (1): if `K` is a nonempty closed convex cone in a real Hilbert space, then the
dual problem `(19.16)`,
`min { (1 / 2) d_{Kᵒ⊖}(z - L^* v)^2 + ⟪v, r⟫ | ‖v‖ ≤ 1 }`,
has at least one solution. -/
theorem argminOn_dual_unitBall_nonempty_for_cone_residualNorm_problem :
    (Argmin[unitBall] dualObj).Nonempty := by
  -- Specialize Example 19.8 to `ψ = ‖·‖` and rewrite `(∂ψ)(0)` as the unit ball.
  rw [← subdifferential_norm_zero_eq_closedUnitBall]
  exact
    argminOn_dual_subdifferential_zero_nonempty_for_cone_positivelyHomogeneous_problem
      (K := K) (hK_nonempty := hK_nonempty) (hK_closed := hK_closed)
      (hK_convex := hK_convex) (hK_cone := hK_cone)
      (ψ := (norm : G → ℝ).toEReal)
      (hψ := norm_toEReal_mem_gammaZero_local)
      (hψ_ph := norm_toEReal_positivelyHomogeneous_local)
      (z := z) (r := r) (L := L)
      (hsri := mem_sri_sub_effectiveDomain_norm_local K hK_nonempty L r)

include hK_cone in
/-- Example 19.9 (2): if `v` solves the dual problem `(19.16)`, then the unique solution of the
cone-constrained primal problem `(19.15)`,
`min { ‖Lx - r‖ + (1 / 2) ‖x - z‖^2 | x ∈ K }`,
is the metric projection `P_K (z - L^* v)`. -/
theorem argminOn_cone_residualNorm_plus_half_sqDist_eq_singleton_projection_of_mem_dualArgmin
    {v : G} (hv : v ∈ Argmin[unitBall] dualObj) :
    Argmin[K] primalObj = ({P_K (z - L.adjoint v)} : Set H) := by
  have hv' : v ∈ Argmin[(∂ ((norm : G → ℝ).toEReal)) (0 : G)] dualObj := by
    -- Convert the closed-unit-ball feasible set into Example 19.8's subdifferential notation.
    rw [subdifferential_norm_zero_eq_closedUnitBall]
    exact hv
  -- Apply the primal-recovery statement from Example 19.8 after the same specialization.
  have hres :=
    argminOn_cone_positivelyHomogeneous_plus_half_sqDist_eq_singleton_projection_of_mem_dualArgmin
      (K := K) (hK_nonempty := hK_nonempty) (hK_closed := hK_closed)
      (hK_convex := hK_convex) (hK_cone := hK_cone)
      (ψ := (norm : G → ℝ).toEReal)
      (hψ := norm_toEReal_mem_gammaZero_local)
      (hψ_ph := norm_toEReal_positivelyHomogeneous_local)
      (z := z) (r := r) (L := L)
      (hsri := mem_sri_sub_effectiveDomain_norm_local K hK_nonempty L r) hv'
  have harg :
      Argmin[K] primalObj =
        Argmin[K] (fun x : H ↦
          (((norm : G → ℝ).toEReal (L x - r) : EReal) +
            (((1 / 2 : ℝ) * ‖x - z‖ ^ 2 : ℝ) : EReal))) := by
    ext x
    constructor
    · rintro ⟨hxK, hmin⟩
      refine ⟨hxK, fun y hy ↦ ?_⟩
      have hle := hmin hy
      change ((‖L x - r‖ : ℝ) : EReal) + (((1 / 2 : ℝ) * ‖x - z‖ ^ 2 : ℝ) : EReal) ≤
        ((‖L y - r‖ : ℝ) : EReal) + (((1 / 2 : ℝ) * ‖y - z‖ ^ 2 : ℝ) : EReal)
      rw [← EReal.coe_add, ← EReal.coe_add]
      exact hle
    · rintro ⟨hxK, hmin⟩
      refine ⟨hxK, fun y hy ↦ ?_⟩
      have hle := hmin hy
      change ((‖L x - r‖ : ℝ) : EReal) + (((1 / 2 : ℝ) * ‖x - z‖ ^ 2 : ℝ) : EReal) ≤
        ((‖L y - r‖ : ℝ) : EReal) + (((1 / 2 : ℝ) * ‖y - z‖ ^ 2 : ℝ) : EReal) at hle
      rw [← EReal.coe_add, ← EReal.coe_add] at hle
      exact hle
  rw [harg]
  exact hres

end PrimalSolutionsViaDualSolutions

end ERealFunction
