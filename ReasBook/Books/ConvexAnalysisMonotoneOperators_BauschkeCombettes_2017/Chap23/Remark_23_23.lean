/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.ProdL2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_18
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Corollary_23_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_22

open scoped Pointwise SetValuedOperator
open ERealFunction

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem resolventYosidaPair_mem_graph_and_reconstruct
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) (x : H) :
    (resolventMap A hA γ x, yosidaApproximationMap A hA γ x) ∈ gra A ∧
      x = resolventMap A hA γ x + (γ : ℝ) • yosidaApproximationMap A hA γ x :=
  (resolvent_yosida_eq_singletons_iff hA.1 γ x
      (resolventMap A hA γ x) (yosidaApproximationMap A hA γ x)).1
    ⟨resolvent_smul_eq_singleton_resolventMap_of_maximal A hA γ x,
      yosidaApproximation_eq_singleton_yosidaApproximationMap_of_maximal A hA γ x⟩

/-- Remark 23.23 (1): for a maximally monotone operator `A`, the pair
`x ↦ (resolventMap A γ x, yosidaApproximationMap A γ x)` defines a graph parameterization
`H ≃ gra A`. -/
noncomputable def resolventYosidaGraphParameterization
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) : H ≃ gra A where
  toFun x :=
    ⟨(resolventMap A hA γ x, yosidaApproximationMap A hA γ x),
      (resolventYosidaPair_mem_graph_and_reconstruct hA γ x).1⟩
  invFun p := p.1.1 + (γ : ℝ) • p.1.2
  left_inv := by
    intro x
    simpa using (resolventYosidaPair_mem_graph_and_reconstruct hA γ x).2.symm
  right_inv := by
    intro p
    let x := p.1.1 + (γ : ℝ) • p.1.2
    apply Subtype.ext
    change
      (resolventMap A hA γ x, yosidaApproximationMap A hA γ x) = p.1
    have hp :
        J[((γ : ℝ) • A)] x = ({p.1.1} : Set H) ∧ ({}^[γ] A) x = ({p.1.2} : Set H) :=
      (resolvent_yosida_eq_singletons_iff hA.1 γ x p.1.1 p.1.2).2 ⟨p.2, rfl⟩
    have hy :
        resolventMap A hA γ x = p.1.1 := by
      apply Set.singleton_injective
      calc
        ({resolventMap A hA γ x} : Set H) = J[((γ : ℝ) • A)] x := by
                symm
                exact resolvent_smul_eq_singleton_resolventMap_of_maximal A hA γ x
        _ = ({p.1.1} : Set H) := hp.1
    have hv :
        yosidaApproximationMap A hA γ x = p.1.2 := by
      apply Set.singleton_injective
      calc
        ({yosidaApproximationMap A hA γ x} : Set H) = ({}^[γ] A) x := by
                symm
                exact yosidaApproximation_eq_singleton_yosidaApproximationMap_of_maximal A hA γ x
        _ = ({p.1.2} : Set H) := hp.2
    exact Prod.ext hy hv

/-- The graph parameterization evaluates to the resolvent/Yosida pair. -/
@[simp] theorem resolventYosidaGraphParameterization_apply
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) (x : H) :
    (resolventYosidaGraphParameterization hA γ x).1 =
      (resolventMap A hA γ x, yosidaApproximationMap A hA γ x) :=
  rfl

/-- The inverse graph map is the explicit affine reconstruction `(y, v) ↦ y + γ • v`. -/
@[simp] theorem resolventYosidaGraphParameterization_symm_apply
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) (p : gra A) :
    (resolventYosidaGraphParameterization hA γ).symm p = p.1.1 + (γ : ℝ) • p.1.2 :=
  rfl

section ProductGraphL2

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.normedSpace Prod.pseudoMetricSpaceMax
attribute [-instance] Prod.pseudoEMetricSpaceMax Prod.emetricSpaceMax Prod.metricSpaceMax
attribute [local instance] prod_pseudoMetricSpace_l2 prod_normedAddCommGroup_l2
  prod_normedSpace_l2 prod_completeSpace_l2 prod_innerProductSpace_l2

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Remark 23.23: the raw-product `ℓ²` distance in coordinates. -/
private theorem prod_l2_dist_eq (p q : H × H) :
    dist p q = Real.sqrt (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) := by
  change dist (WithLp.toLp 2 p) (WithLp.toLp 2 q) = _
  rw [WithLp.prod_dist_eq_of_L2, dist_eq_norm, dist_eq_norm]
  rfl

/-- The resolvent/Yosida graph parameterization is
`sqrt (1 + ((γ : ℝ)⁻¹)^2)`-Lipschitz for the Chapter 9 raw-product `ℓ²` graph metric on
`gra A ⊆ H × H`. -/
theorem resolventYosidaGraphParameterization_lipschitzWith
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + ((γ : ℝ)⁻¹)^2)))
      (resolventYosidaGraphParameterization hA γ) := by
  refine LipschitzWith.of_dist_le_mul (α := H) (β := gra A) fun x y ↦ ?_
  have hγ : 0 < (γ : ℝ) := γ.2
  obtain ⟨hx, hx'⟩ := resolventYosidaPair_mem_graph_and_reconstruct hA γ x
  obtain ⟨hy, hy'⟩ := resolventYosidaPair_mem_graph_and_reconstruct hA γ y
  have hmono := hA.1 hx hy
  rw [Subtype.dist_eq, prod_l2_dist_eq, resolventYosidaGraphParameterization_apply,
    resolventYosidaGraphParameterization_apply, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    dist_eq_norm]
  generalize resolventMap A hA γ x = a at hx' hmono ⊢
  generalize resolventMap A hA γ y = b at hy' hmono ⊢
  generalize yosidaApproximationMap A hA γ x = c at hx' hmono ⊢
  generalize yosidaApproximationMap A hA γ y = d at hy' hmono ⊢
  -- Expand `x - y = (a - b) + γ (c - d)` and use monotonicity.
  have hdiff : x - y = (a - b) + (γ : ℝ) • (c - d) := by
    rw [hx', hy', smul_sub]
    abel
  have hsq : ‖a - b‖ ^ 2 + (γ : ℝ) ^ 2 * ‖c - d‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_of_nonneg hγ.le]
    have h := mul_nonneg hγ.le hmono
    linarith
  have hsecond : ‖c - d‖ ^ 2 ≤ ((γ : ℝ)⁻¹) ^ 2 * ‖x - y‖ ^ 2 := by
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    linarith [sq_nonneg ‖a - b‖]
  have hfirst : ‖a - b‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    linarith [mul_nonneg (sq_nonneg (γ : ℝ)) (sq_nonneg ‖c - d‖)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-- The inverse graph map `(y, v) ↦ y + γ • v` is
`sqrt (1 + (γ : ℝ)^2)`-Lipschitz for the Chapter 9 raw-product `ℓ²` graph metric on
`gra A ⊆ H × H`. -/
theorem resolventYosidaGraphParameterization_symm_lipschitzWith
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (γ : PosReal) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + (γ : ℝ)^2)))
      ((resolventYosidaGraphParameterization hA γ).symm : gra A → H) := by
  refine LipschitzWith.of_dist_le_mul (α := gra A) (β := H) fun p q ↦ ?_
  have hγ : 0 < (γ : ℝ) := γ.2
  rw [Subtype.dist_eq, prod_l2_dist_eq, resolventYosidaGraphParameterization_symm_apply,
    resolventYosidaGraphParameterization_symm_apply, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    dist_eq_norm, ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have hnorm : ‖p.1.1 + (γ : ℝ) • p.1.2 - (q.1.1 + (γ : ℝ) • q.1.2)‖ ≤
      ‖p.1.1 - q.1.1‖ + (γ : ℝ) * ‖p.1.2 - q.1.2‖ := by
    rw [show p.1.1 + (γ : ℝ) • p.1.2 - (q.1.1 + (γ : ℝ) • q.1.2) =
      (p.1.1 - q.1.1) + (γ : ℝ) • (p.1.2 - q.1.2) by rw [smul_sub]; abel]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
  -- Cauchy--Schwarz in the plane.
  calc ‖p.1.1 + (γ : ℝ) • p.1.2 - (q.1.1 + (γ : ℝ) • q.1.2)‖ ^ 2 ≤
        (‖p.1.1 - q.1.1‖ + (γ : ℝ) * ‖p.1.2 - q.1.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (1 + (γ : ℝ) ^ 2) * (‖p.1.1 - q.1.1‖ ^ 2 + ‖p.1.2 - q.1.2‖ ^ 2) := by
        nlinarith [sq_nonneg ((γ : ℝ) * ‖p.1.1 - q.1.1‖ - ‖p.1.2 - q.1.2‖)]

end ProductGraphL2

/-- Remark 23.23 (2): setting `γ = 1` yields the Minty parameterization
`x ↦ (resolventMap A (1 : PosReal) x, resolventMap A⁻¹ (1 : PosReal) x)` of `gra A`. -/
theorem resolventYosidaGraphParameterization_one_apply_eq_minty
    {A : SetValuedOperator H H} (hA : Maximal IsMonotone A) (x : H) :
    (resolventYosidaGraphParameterization hA (1 : PosReal) x).1 =
      (resolventMap A hA (1 : PosReal) x,
        resolventMap A⁻¹ (Maximal.inverse hA) (1 : PosReal) x) := by
  have hyosida :
      yosidaApproximationMap A hA (1 : PosReal) x =
        resolventMap A⁻¹ (Maximal.inverse hA) (1 : PosReal) x := by
    apply Set.singleton_injective
    calc
      ({yosidaApproximationMap A hA (1 : PosReal) x} : Set H)
          = ({}^[(1 : PosReal)] A) x := by
              symm
              exact
                yosidaApproximation_eq_singleton_yosidaApproximationMap_of_maximal
                  A hA (1 : PosReal) x
      _ = J[A⁻¹] x := by
            rw [yosidaApproximation_one_eq_resolvent_inverse hA]
      _ = J[((1 : ℝ) • A⁻¹)] x := by
            simp
      _ = ({resolventMap A⁻¹ (Maximal.inverse hA) (1 : PosReal) x} : Set H) := by
            exact
              resolvent_smul_eq_singleton_resolventMap_of_maximal A⁻¹
                (Maximal.inverse hA) (1 : PosReal) x
  exact Prod.ext rfl hyosida

end SetValuedOperator
