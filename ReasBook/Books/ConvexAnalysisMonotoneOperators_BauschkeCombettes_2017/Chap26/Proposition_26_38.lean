/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Example_20_26
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Problem_26_28
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_33
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_37
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Theorem_26_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Theorem_26_34
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Example_29_19

open Filter
open ERealFunction
open scoped InnerProductSpace Pointwise SetValuedOperator Topology

universe u v

namespace SetValuedOperator

noncomputable section

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- An orbit `x`, `y`, `u`, `v`, `p`, `q`, `s`, `t` satisfies the composite Douglas--Rachford
recursion `(26.108)` from Proposition 26.38, where the source operator
`Q = (Id + L^* L)⁻¹` is realized by `(1 + L.adjoint.comp L).inverse`. -/
structure IsCompositeDouglasRachfordOrbit
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (L : H →L[ℝ] K) (γ : PosReal) (lam : ℕ → ℝ) (s0 : H) (t0 : K)
    (x : ℕ → H) (y : ℕ → K) (u : ℕ → H) (v : ℕ → K) (p : ℕ → H) (q : ℕ → K)
    (s : ℕ → H) (t : ℕ → K) : Prop where
  /-- The `s`-sequence starts from the prescribed initial point `s₀`. -/
  s_zero : s 0 = s0
  /-- The `t`-sequence starts from the prescribed initial point `t₀`. -/
  t_zero : t 0 = t0
  /-- The primal resolvent step is `xₙ ∈ J_{γ A}(sₙ + γ z)`. -/
  x_mem : ∀ n : ℕ, x n ∈ J[((γ : ℝ) • A)] (s n + (γ : ℝ) • z)
  /-- The translated codomain resolvent step is `yₙ ∈ r + J_{γ B}(tₙ - r)`. -/
  y_mem : ∀ n : ℕ, y n ∈ ({r} : Set K) + J[((γ : ℝ) • B)] (t n - r)
  /-- The primal residual is `uₙ = γ⁻¹ (sₙ - xₙ)`. -/
  u_eq : ∀ n : ℕ, u n = ((γ : ℝ)⁻¹ : ℝ) • (s n - x n)
  /-- The dual residual is `vₙ = γ⁻¹ (tₙ - yₙ)`. -/
  v_eq : ∀ n : ℕ, v n = ((γ : ℝ)⁻¹ : ℝ) • (t n - y n)
  /-- The graph-projection primal step is
  `pₙ = Q(2 xₙ - sₙ + L^*(2 yₙ - tₙ))`
  with `Q = (Id + L^* L)⁻¹`. -/
  p_eq :
      ∀ n : ℕ,
        p n =
          (1 + L.adjoint.comp L).inverse
            ((2 : ℝ) • x n - s n + L.adjoint ((2 : ℝ) • y n - t n))
  /-- The graph-projection codomain step is `qₙ = L pₙ`. -/
  q_eq : ∀ n : ℕ, q n = L (p n)
  /-- The relaxed primal update is `sₙ₊₁ = sₙ + λₙ (pₙ - xₙ)`. -/
  s_succ_eq : ∀ n : ℕ, s (n + 1) = s n + lam n • (p n - x n)
  /-- The relaxed codomain update is `tₙ₊₁ = tₙ + λₙ (qₙ - yₙ)`. -/
  t_succ_eq : ∀ n : ℕ, t (n + 1) = t n + lam n • (q n - y n)

/-- Helper for Proposition 26.38: a point `p` with `γ⁻¹ (x - p) ∈ C p` is the resolvent value at
`x`. -/
private theorem resolventMap_eq_of_inv_smul_sub_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : SetValuedOperator E E}
    (hC : Maximal IsMonotone C) (γ : PosReal) {x p : E} (h : (γ : ℝ)⁻¹ • (x - p) ∈ C p) :
    resolventMap C hC γ x = p := by
  have hp : p ∈ J[((γ : ℝ) • C)] x := (mem_resolvent_smul_iff_mem_graph C γ x p).2 h
  rw [resolvent_smul_eq_singleton_resolventMap_of_maximal C hC γ x] at hp
  exact (Set.mem_singleton_iff.1 hp).symm

section ProductSpace

open scoped Set

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.normedSpace Prod.pseudoMetricSpaceMax Prod.seminormedAddGroup
attribute [local instance] ERealFunction.prod_pseudoMetricSpace_l2
attribute [local instance] ERealFunction.prod_normedAddCommGroup_l2
attribute [local instance] ERealFunction.prod_normedSpace_l2
attribute [local instance] ERealFunction.prod_completeSpace_l2
attribute [local instance] ERealFunction.prod_innerProductSpace_l2

/-- Helper for Proposition 26.38: the normal cone to the graph of `L` is maximally monotone. -/
private theorem normalCone_graph_maximal (L : H →L[ℝ] K) :
    Maximal IsMonotone (N[(L.toLinearMap.graph : Set (H × K))]) := by
  refine Set.normalCone_isMaximallyMonotone ⟨0, L.toLinearMap.graph.zero_mem⟩ ?_
    L.toLinearMap.graph.convex
  exact isClosed_eq continuous_snd (L.continuous.comp continuous_fst)

/-- Helper for Proposition 26.38: the source recursion is the relaxed Douglas--Rachford iteration in
the `ℓ²` product for the normal cone to the graph of `L` and the operator
`(x, y) ↦ (-z + A x) × B (y - r)`. -/
private theorem exists_kuhn_tucker_weakLimit_of_orbit
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (L : H →L[ℝ] K) (hA : Maximal IsMonotone A) (hB : Maximal IsMonotone B)
    (hP : (composite_primal_inclusion_solution_set z A r B L).Nonempty)
    (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) 2)
    (hdiv : Tendsto (fun N ↦ Finset.sum (Finset.range N) (fun n ↦ lam n * (2 - lam n)))
      atTop atTop)
    (γ : PosReal) (s0 : H) (t0 : K)
    {x : ℕ → H} {y : ℕ → K} {u : ℕ → H} {v : ℕ → K} {p : ℕ → H} {q : ℕ → K}
    {s : ℕ → H} {t : ℕ → K}
    (hOrbit : IsCompositeDouglasRachfordOrbit z A r B L γ lam s0 t0 x y u v p q s t) :
    ∃ xbar vbar,
      (xbar, vbar) ∈ composite_kuhn_tucker_points z A r B L ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xbar)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ K (v n)) atTop (𝓝 (toWeakSpace ℝ K vbar)) := by
  have hN := normalCone_graph_maximal L
  have hC : Maximal IsMonotone (A.addConst (-z) × B.translate r) :=
    Maximal.prod (Maximal.addConst hA (-z)) (Maximal.translate hB r)
  have hzero : (primal_inclusion_solution_set (N[(L.toLinearMap.graph : Set (H × K))])
      (A.addConst (-z) × B.translate r)).Nonempty := by
    obtain ⟨a, ha⟩ := hP
    exact ⟨(a, L a),
      (mem_primal_inclusion_solution_set_normalCone_graph_iff z A r B L a (L a)).2 ⟨rfl, ha⟩⟩
  -- The first resolvent step gives `(x n, y n)`.
  have hfirst : ∀ n, resolventMap _ hC γ (s n, t n) = (x n, y n) := by
    intro n
    refine resolventMap_eq_of_inv_smul_sub_mem hC γ ⟨?_, ?_⟩
    · change (γ : ℝ)⁻¹ • (s n - x n) ∈ A.addConst (-z) (x n)
      have hx : (γ : ℝ)⁻¹ • (s n + (γ : ℝ) • z - x n) ∈ A (x n) :=
        (mem_resolvent_smul_iff_mem_graph A γ _ _).1 (hOrbit.x_mem n)
      rw [addConst_apply, Set.singleton_add]
      refine ⟨_, hx, ?_⟩
      change -z + (γ : ℝ)⁻¹ • (s n + (γ : ℝ) • z - x n) = (γ : ℝ)⁻¹ • (s n - x n)
      rw [show s n + (γ : ℝ) • z - x n = s n - x n + (γ : ℝ) • z by abel, smul_add,
        inv_smul_smul₀ γ.2.ne']
      abel
    · change (γ : ℝ)⁻¹ • (t n - y n) ∈ B (y n - r)
      have hy := hOrbit.y_mem n
      rw [Set.singleton_add] at hy
      obtain ⟨w, hw, hwy⟩ := hy
      have hwy' : r + w = y n := hwy
      have hw' : (γ : ℝ)⁻¹ • (t n - r - w) ∈ B w :=
        (mem_resolvent_smul_iff_mem_graph B γ _ _).1 hw
      rwa [← hwy', add_sub_cancel_left, ← sub_sub]
  -- The second resolvent step is the projection onto the graph of `L` and gives `(p n, q n)`.
  have hsecond : ∀ n, resolventMap _ hN γ ((2 : ℝ) • (x n, y n) - (s n, t n)) = (p n, q n) := by
    intro n
    refine resolventMap_eq_of_inv_smul_sub_mem hN γ ?_
    refine (mem_normalCone_graph_iff L (p n) _ (q n) _).2 ⟨hOrbit.q_eq n, ?_⟩
    change (γ : ℝ)⁻¹ • ((2 : ℝ) • x n - s n - p n) =
      -L.adjoint ((γ : ℝ)⁻¹ • ((2 : ℝ) • y n - t n - q n))
    have hinv : p n + L.adjoint (L (p n)) =
        (2 : ℝ) • x n - s n + L.adjoint ((2 : ℝ) • y n - t n) := by
      have h := one_add_comp_adjoint_inverse_apply L.adjoint
        ((2 : ℝ) • x n - s n + L.adjoint ((2 : ℝ) • y n - t n))
      rw [ContinuousLinearMap.adjoint_adjoint] at h
      rw [hOrbit.p_eq n]
      exact h
    rw [map_smul, ← smul_neg, hOrbit.q_eq n, map_sub L.adjoint, neg_sub]
    congr 1
    rw [sub_eq_sub_iff_add_eq_add, ← hinv, add_comm]
  -- Hence the orbit is the Douglas--Rachford iteration.
  have hiter : ∀ n, douglasRachfordIteration _ _ hN hC γ lam (s0, t0) n = (s n, t n) := by
    intro n
    induction n with
    | zero =>
      change ((s0, t0) : H × K) = (s 0, t 0)
      rw [hOrbit.s_zero, hOrbit.t_zero]
    | succ n ih =>
      change douglasRachfordIteration _ _ hN hC γ lam (s0, t0) n +
        lam n • (douglasRachfordOperator (resolventMap _ hN γ) (resolventMap _ hC γ)
          (douglasRachfordIteration _ _ hN hC γ lam (s0, t0) n) -
            douglasRachfordIteration _ _ hN hC γ lam (s0, t0) n) = _
      rw [ih, douglasRachfordOperator_apply, hfirst n, hsecond n, hOrbit.s_succ_eq,
        hOrbit.t_succ_eq]
      refine Prod.ext ?_ ?_
      · change s n + lam n • (p n + s n - x n - s n) = s n + lam n • (p n - x n)
        congr 2
        abel
      · change t n + lam n • (q n + t n - y n - t n) = t n + lam n • (q n - y n)
        congr 2
        abel
  -- Theorem 26.11 gives the weak limits and the limiting graph relations.
  obtain ⟨w, hwfix, hw⟩ := douglasRachfordAlgorithm_exists_fixedPoint_tendsto_weakly
    _ _ hN hC lam γ (s0, t0) hzero hlam hdiv
  have hprimal := (douglasRachfordAlgorithm_primal_auxiliary_tendsto_weakly
    _ _ hN hC lam γ (s0, t0) hzero hlam hdiv hwfix hw).1
  have hdual := douglasRachfordAlgorithm_dual_tendsto_weakly
    _ _ hN hC lam γ (s0, t0) hzero hlam hdiv hwfix hw
  obtain ⟨hgraph1, hgraph2⟩ := douglasRachfordLimitGraphData _ _ hN hC γ hwfix
  generalize resolventMap _ hC γ w = a at hprimal hgraph1 hgraph2
  generalize yosidaApproximationMap _ hC γ w = b at hdual hgraph1 hgraph2
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  refine ⟨a₁, b₂, ?_, ?_, ?_⟩
  · obtain ⟨ha, hb⟩ := (mem_normalCone_graph_iff L a₁ (-b₁) a₂ (-b₂)).1 hgraph1
    rw [map_neg, neg_neg, neg_eq_iff_eq_neg] at hb
    obtain ⟨h1, h2⟩ : b₁ ∈ A.addConst (-z) a₁ ∧ b₂ ∈ B (a₂ - r) := hgraph2
    rw [addConst_apply, Set.singleton_add] at h1
    obtain ⟨c, hc, hcb⟩ := h1
    have hcb' : -z + c = b₁ := hcb
    refine (mem_composite_kuhn_tucker_points_iff z A r B L a₁ b₂).2 ⟨?_, ?_⟩
    · rwa [show z - L.adjoint b₂ = c by rw [sub_eq_add_neg, ← hb, ← hcb', add_neg_cancel_left]]
    · rw [mem_inverse_iff, ← ha]
      exact h2
  · refine (tendsto_toWeakSpace_fst_of_tendsto_toWeakSpace_product hprimal).congr fun n ↦ ?_
    change toWeakSpace ℝ H (resolventMap _ hC γ
      (douglasRachfordIteration _ _ hN hC γ lam (s0, t0) n)).1 = _
    rw [hiter n, hfirst n]
  · refine (tendsto_toWeakSpace_snd_of_tendsto_toWeakSpace_product hdual).congr fun n ↦ ?_
    change toWeakSpace ℝ K (yosidaApproximationMap _ hC γ
      (douglasRachfordIteration _ _ hN hC γ lam (s0, t0) n)).2 = _
    rw [hiter n, yosidaApproximationMap_apply, hfirst n, hOrbit.v_eq n]
    rfl

end ProductSpace

/-- Companion bridge for Proposition 26.38: the source recursion `(26.108)` is the coordinate
form of a product-space Douglas--Rachford orbit, so the primal and dual residual sequences
converge weakly to a Kuhn--Tucker pair for the composite inclusion problem. -/
theorem compositeDouglasRachford_primal_dual_tendsto_weakly_to_composite_kuhn_tucker_point
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (L : H →L[ℝ] K) (hA : Maximal IsMonotone A) (hB : Maximal IsMonotone B)
    (hP : (composite_primal_inclusion_solution_set z A r B L).Nonempty)
    (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) 2)
    (hdiv :
      Tendsto
        (fun N ↦
          Finset.sum (Finset.range N)
            (fun n ↦ lam n * (2 - lam n)))
        atTop atTop)
    (γ : PosReal) (s0 : H) (t0 : K)
    {x : ℕ → H} {y : ℕ → K} {u : ℕ → H} {v : ℕ → K} {p : ℕ → H} {q : ℕ → K}
    {s : ℕ → H} {t : ℕ → K}
    (hOrbit : IsCompositeDouglasRachfordOrbit z A r B L γ lam s0 t0 x y u v p q s t) :
    ∃ xbar vbar,
      (xbar, vbar) ∈ composite_kuhn_tucker_points z A r B L ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xbar)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ K (v n)) atTop (𝓝 (toWeakSpace ℝ K vbar)) :=
  exists_kuhn_tucker_weakLimit_of_orbit z A r B L hA hB hP lam hlam hdiv γ s0 t0 hOrbit

/-- Proposition 26.38 (1): in the composite inclusion setting of Problem 26.28, assume `A` and
`B` are maximally monotone, the primal solution set is nonempty, and the relaxation parameters
`λₙ` satisfy the Douglas--Rachford hypotheses from Theorem 26.11. Then every orbit satisfying the
source recursion `(26.108)` has its primal sequence `xₙ` converging weakly to a point of
`composite_primal_inclusion_solution_set z A r B L`. -/
theorem compositeDouglasRachford_primal_tendsto_weakly_to_composite_primal_solution
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (L : H →L[ℝ] K) (hA : Maximal IsMonotone A) (hB : Maximal IsMonotone B)
    (hP : (composite_primal_inclusion_solution_set z A r B L).Nonempty)
    (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) 2)
    (hdiv :
      Tendsto
        (fun N ↦
          Finset.sum (Finset.range N)
            (fun n ↦ lam n * (2 - lam n)))
        atTop atTop)
    (γ : PosReal) (s0 : H) (t0 : K)
    {x : ℕ → H} {y : ℕ → K} {u : ℕ → H} {v : ℕ → K} {p : ℕ → H} {q : ℕ → K}
    {s : ℕ → H} {t : ℕ → K}
    (hOrbit : IsCompositeDouglasRachfordOrbit z A r B L γ lam s0 t0 x y u v p q s t) :
    ∃ xbar ∈ composite_primal_inclusion_solution_set z A r B L,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xbar)) := by
  obtain ⟨xbar, vbar, hkt, hx, hv⟩ :=
    compositeDouglasRachford_primal_dual_tendsto_weakly_to_composite_kuhn_tucker_point
      z A r B L hA hB hP lam hlam hdiv γ s0 t0 hOrbit
  have hsol :
      (xbar, vbar) ∈
        composite_primal_inclusion_solution_set z A r B L ×ˢ
          composite_dual_inclusion_solution_set z A r B L :=
    composite_kuhn_tucker_points_subset_product_solution_sets z A r B L hkt
  exact ⟨xbar, hsol.1, hx⟩

/-- Proposition 26.38 (2): under the same assumptions and recursion `(26.108)`, the dual
residual sequence `vₙ` converges weakly to a point of
`composite_dual_inclusion_solution_set z A r B L`. -/
theorem compositeDouglasRachford_dual_tendsto_weakly_to_composite_dual_solution
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (L : H →L[ℝ] K) (hA : Maximal IsMonotone A) (hB : Maximal IsMonotone B)
    (hP : (composite_primal_inclusion_solution_set z A r B L).Nonempty)
    (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) 2)
    (hdiv :
      Tendsto
        (fun N ↦
          Finset.sum (Finset.range N)
            (fun n ↦ lam n * (2 - lam n)))
        atTop atTop)
    (γ : PosReal) (s0 : H) (t0 : K)
    {x : ℕ → H} {y : ℕ → K} {u : ℕ → H} {v : ℕ → K} {p : ℕ → H} {q : ℕ → K}
    {s : ℕ → H} {t : ℕ → K}
    (hOrbit : IsCompositeDouglasRachfordOrbit z A r B L γ lam s0 t0 x y u v p q s t) :
    ∃ vbar ∈ composite_dual_inclusion_solution_set z A r B L,
      Tendsto (fun n ↦ toWeakSpace ℝ K (v n)) atTop (𝓝 (toWeakSpace ℝ K vbar)) := by
  obtain ⟨xbar, vbar, hkt, hx, hv⟩ :=
    compositeDouglasRachford_primal_dual_tendsto_weakly_to_composite_kuhn_tucker_point
      z A r B L hA hB hP lam hlam hdiv γ s0 t0 hOrbit
  have hsol :
      (xbar, vbar) ∈
        composite_primal_inclusion_solution_set z A r B L ×ˢ
          composite_dual_inclusion_solution_set z A r B L :=
    composite_kuhn_tucker_points_subset_product_solution_sets z A r B L hkt
  exact ⟨vbar, hsol.2, hv⟩

end

end SetValuedOperator
