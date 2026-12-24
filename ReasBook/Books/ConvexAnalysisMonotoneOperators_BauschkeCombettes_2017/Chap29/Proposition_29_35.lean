/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Definition_1_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.ProductL2Scope
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Definition_29_40

open SetValuedOperator
open scoped ERealFunction.ProductL2 InnerProductSpace Pointwise

universe u

namespace ERealFunction

noncomputable section

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (f : H → ℝ)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A real pair belongs to `epigraph f.toEReal.asEReal` exactly when its second coordinate lies
above `f x`. -/
@[simp] theorem mem_epigraph_toEReal_iff (x : H) (ξ : ℝ) :
    (x, ξ) ∈ epigraph f.toEReal.asEReal ↔ f x ≤ ξ := by
  simp [Function.asEReal_apply, Function.toEReal_apply]

/-- The epigraph of a continuous convex real-valued function is a Chebyshev set in `H × ℝ`. -/
theorem isChebyshev_epigraph_of_continuous_convex
    (hcont : Continuous f) (hconv : _root_.ConvexOn ℝ Set.univ f) :
    IsChebyshev (epigraph f.toEReal.asEReal) := by
  apply isChebyshev_of_nonempty_isClosed_convex
  · refine ⟨((0 : H), f 0), ?_⟩
    simp
  · simpa [epigraph, Function.asEReal_apply, Function.toEReal_apply] using
      (IsClosed.epigraph isClosed_univ hcont.continuousOn)
  · simpa [epigraph, Function.asEReal_apply, Function.toEReal_apply] using
      hconv.convex_epigraph

/-- Proposition 29.35: if `f : H → ℝ` is convex and continuous, if
`C = epigraph f.toEReal.asEReal = {(x, ξ) | f x ≤ ξ}`, and if `(z, ζ) ∉ C`, then the inclusion
`z ∈ x + (f x - ζ) ∂ f(x)` has a unique solution `xbar`, and the metric projection of `(z, ζ)`
onto `C` is `(xbar, f xbar)`. -/
theorem existsUnique_subgradient_solution_and_projection_eq_of_not_mem_epigraph
    (hcont : Continuous f) (hconv : _root_.ConvexOn ℝ Set.univ f)
    (z : H) (ζ : ℝ) (hz : (z, ζ) ∉ epigraph f.toEReal.asEReal) :
    ∃! xbar : H,
      z ∈ ({xbar} : Set H) + (f xbar - ζ) • ((∂ f.toEReal) xbar) ∧
        P[epigraph f.toEReal.asEReal,
          isChebyshev_epigraph_of_continuous_convex f hcont hconv] (z, ζ) = (xbar, f xbar) := by
  set p := P[epigraph f.toEReal.asEReal,
    isChebyshev_epigraph_of_continuous_convex f hcont hconv] (z, ζ) with hp
  have hC : Convex ℝ (epigraph f.toEReal.asEReal) := by
    simpa [epigraph, Function.asEReal_apply, Function.toEReal_apply] using hconv.convex_epigraph
  obtain ⟨hpC, hvar⟩ := (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos
    (isChebyshev_epigraph_of_continuous_convex f hcont hconv) hC).1 hp
  obtain ⟨x, ξ, hxξ⟩ : ∃ x ξ, p = (x, ξ) := ⟨p.1, p.2, rfl⟩
  rw [hxξ] at hpC hvar
  have hfx : f x ≤ ξ := (mem_epigraph_toEReal_iff f x ξ).1 hpC
  -- The variational inequality of the projection, in coordinates.
  have hineq : ∀ (y : H) (η : ℝ), f y ≤ η →
      ⟪y - x, z - x⟫_ℝ + (η - ξ) * (ζ - ξ) ≤ 0 := by
    intro y η hη
    have h := hvar (y, η) ((mem_epigraph_toEReal_iff f y η).2 hη)
    change ⟪y - x, z - x⟫_ℝ + (ζ - ξ) * (η - ξ) ≤ 0 at h
    rwa [mul_comm (η - ξ)]
  have hzf : ζ < f z := by
    by_contra! h
    exact hz ((mem_epigraph_toEReal_iff f z ζ).2 h)
  -- Moving up from the projection shows `ζ ≤ ξ`; equality would force `z = x`.
  have hle : ζ ≤ ξ := by
    have h := hineq x (ξ + 1) (by linarith)
    rw [sub_self, inner_zero_left] at h
    linarith
  have hlt : ζ < ξ := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have h := hineq z (f z) le_rfl
    rw [heq, sub_self, mul_zero, add_zero, real_inner_self_eq_norm_sq] at h
    have hzx : z = x := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      nlinarith [norm_nonneg (z - x)]
    rw [hzx] at hzf
    linarith
  -- The projection lies on the graph of `f`.
  have hξ : ξ = f x := by
    have h := hineq x (f x) le_rfl
    rw [sub_self, inner_zero_left, zero_add] at h
    nlinarith
  subst hξ
  have hpos : 0 < f x - ζ := sub_pos.2 hlt
  have hsub : (f x - ζ)⁻¹ • (z - x) ∈ (∂ f.toEReal) x := by
    rw [mem_subdifferential_iff]
    intro y
    have h := hineq y (f y) le_rfl
    have hreal : ⟪y - x, (f x - ζ)⁻¹ • (z - x)⟫_ℝ + f x ≤ f y := by
      have hdiv : (f x - ζ)⁻¹ * ⟪y - x, z - x⟫_ℝ ≤ f y - f x := by
        rw [inv_mul_le_iff₀ hpos]
        nlinarith
      rw [real_inner_smul_right]
      linarith
    change (⟪y - x, (f x - ζ)⁻¹ • (z - x)⟫_ℝ : EReal) + ((f x : ℝ) : EReal) ≤ ((f y : ℝ) : EReal)
    exact_mod_cast hreal
  refine ⟨x, ⟨?_, hxξ⟩, fun y hy ↦ ?_⟩
  · refine Set.mem_add.2 ⟨x, rfl, _, Set.smul_mem_smul_set hsub, ?_⟩
    rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]
  · exact (congrArg Prod.fst (hxξ.symm.trans hy.2)).symm

/-- Proposition 29.35: the first coordinate of the metric projection of `(z, ζ)` onto
`epigraph f.toEReal.asEReal` satisfies the source subgradient inclusion. -/
theorem projection_fst_mem_subgradient_translate_of_not_mem_epigraph
    (hcont : Continuous f) (hconv : _root_.ConvexOn ℝ Set.univ f)
    (z : H) (ζ : ℝ) (hz : (z, ζ) ∉ epigraph f.toEReal.asEReal) :
    z ∈
      ({(P[epigraph f.toEReal.asEReal,
          isChebyshev_epigraph_of_continuous_convex f hcont hconv] (z, ζ)).1} : Set H) +
        (f ((P[epigraph f.toEReal.asEReal,
            isChebyshev_epigraph_of_continuous_convex f hcont hconv]
            (z, ζ)).1) - ζ) •
          ((∂ f.toEReal)
            ((P[epigraph f.toEReal.asEReal,
                isChebyshev_epigraph_of_continuous_convex f hcont hconv]
              (z, ζ)).1)) := by
  let p :=
    P[epigraph f.toEReal.asEReal,
      isChebyshev_epigraph_of_continuous_convex f hcont hconv] (z, ζ)
  rcases ExistsUnique.exists
      (existsUnique_subgradient_solution_and_projection_eq_of_not_mem_epigraph
        f hcont hconv z ζ hz) with
    ⟨xbar, hsub, hproj⟩
  have hfst : xbar = p.1 := by
    simpa [p] using (congrArg Prod.fst hproj).symm
  simpa [p, hfst] using hsub

/-- Proposition 29.35: the metric projection of `(z, ζ)` onto `epigraph f.toEReal.asEReal` lies on
the graph of `f`. -/
theorem projection_eq_fst_and_value_of_not_mem_epigraph
    (hcont : Continuous f) (hconv : _root_.ConvexOn ℝ Set.univ f)
    (z : H) (ζ : ℝ) (hz : (z, ζ) ∉ epigraph f.toEReal.asEReal) :
    P[epigraph f.toEReal.asEReal,
      isChebyshev_epigraph_of_continuous_convex f hcont hconv] (z, ζ) =
      ((P[epigraph f.toEReal.asEReal,
          isChebyshev_epigraph_of_continuous_convex f hcont hconv]
          (z, ζ)).1,
        f ((P[epigraph f.toEReal.asEReal,
            isChebyshev_epigraph_of_continuous_convex f hcont hconv]
            (z, ζ)).1)) := by
  let p :=
    P[epigraph f.toEReal.asEReal,
      isChebyshev_epigraph_of_continuous_convex f hcont hconv] (z, ζ)
  rcases ExistsUnique.exists
      (existsUnique_subgradient_solution_and_projection_eq_of_not_mem_epigraph
        f hcont hconv z ζ hz) with
    ⟨xbar, _, hproj⟩
  have hfst : xbar = p.1 := by
    simpa [p] using (congrArg Prod.fst hproj).symm
  calc
    p = (xbar, f xbar) := by simpa [p] using hproj
    _ = (p.1, f p.1) := by rw [hfst]

/-- Proposition 29.35: the ordinate of the metric projection of `(z, ζ)` onto
`epigraph f.toEReal.asEReal` is the value of `f` at its abscissa. -/
theorem projection_snd_eq_value_of_not_mem_epigraph
    (hcont : Continuous f) (hconv : _root_.ConvexOn ℝ Set.univ f)
    (z : H) (ζ : ℝ) (hz : (z, ζ) ∉ epigraph f.toEReal.asEReal) :
    (P[epigraph f.toEReal.asEReal,
        isChebyshev_epigraph_of_continuous_convex f hcont hconv] (z, ζ)).2 =
      f ((P[epigraph f.toEReal.asEReal,
          isChebyshev_epigraph_of_continuous_convex f hcont hconv]
          (z, ζ)).1) := by
  simpa using
    congrArg Prod.snd
      (projection_eq_fst_and_value_of_not_mem_epigraph f hcont hconv z ζ hz)

end

end

end ERealFunction
