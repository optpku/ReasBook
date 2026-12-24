/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap07.Definition_7_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Example_12_21
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Theorem_14_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Example_19_10
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap28.Proposition_28_16

open Filter
open Set
open scoped InnerProductSpace Pointwise Topology

noncomputable section

universe u v

namespace ERealFunction

section BestApproximationPrimalDualAlgorithm

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Helper for the best-approximation specialization: `0 ∈ sri (L '' C - D)` forces `C` to be
nonempty. -/
private theorem nonempty_of_zero_mem_sri_image_sub_left
    (C : Set H) (D : Set K) (L : H →L[ℝ] K)
    (hsri : (0 : K) ∈ Set.strongRelativeInterior (L '' C - D)) :
    C.Nonempty := by
  obtain ⟨_, ⟨x, hx, _⟩, _, _, _⟩ := Set.mem_sub.1 (Set.mem_strongRelativeInterior_iff.1 hsri).1
  exact ⟨x, hx⟩

/-- Helper for the best-approximation specialization: `0 ∈ sri (L '' C - D)` forces `D` to be
nonempty. -/
private theorem nonempty_of_zero_mem_sri_image_sub_right
    (C : Set H) (D : Set K) (L : H →L[ℝ] K)
    (hsri : (0 : K) ∈ Set.strongRelativeInterior (L '' C - D)) :
    D.Nonempty := by
  obtain ⟨_, _, y, hy, _⟩ := Set.mem_sub.1 (Set.mem_strongRelativeInterior_iff.1 hsri).1
  exact ⟨y, hy⟩

/-- The feasible set of the constrained best-approximation problem `(28.68)`. -/
def bestApproximationFeasibleSet (C : Set H) (D : Set K) (L : H →L[ℝ] K) : Set H :=
  C ∩ L ⁻¹' D

/-- The primal objective in `(28.68)`, namely `x ↦ ‖x - z‖`. -/
def bestApproximationPrimalObjective (z : H) : H → EReal :=
  fun x ↦ (‖x - z‖ : ℝ)

/-- The dual objective in `(28.69)`, namely
`v ↦ (1 / 2) ‖z - L^* v‖² - (1 / 2) d_C(z - L^* v)² + σ_D(v)`. -/
def bestApproximationDualObjective
    (C : Set H) (D : Set K) (z : H) (L : H →L[ℝ] K) : K → EReal :=
  fun v ↦
    ((((1 / 2 : ℝ) * ‖z - L.adjoint v‖ ^ (2 : ℕ) : ℝ) : EReal) -
      ((((1 / 2 : ℝ) * Metric.infDist (z - L.adjoint v) C ^ (2 : ℕ) : ℝ) : EReal))) +
        σ[D] v

variable {C : Set H} (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable {D : Set K} (hD_closed : IsClosed D) (hD_convex : Convex ℝ D)
variable (z : H) (L : H →L[ℝ] K)
variable (hsri : (0 : K) ∈ Set.strongRelativeInterior (L '' C - D))

local notation "hC_cheb" =>
  isChebyshev_of_nonempty_isClosed_convex
    (nonempty_of_zero_mem_sri_image_sub_left C D L hsri) hC_closed hC_convex

local notation "hC_gamma" =>
  indicator_mem_gammaZero_of_nonempty_isClosed_convex
    (nonempty_of_zero_mem_sri_image_sub_left C D L hsri) hC_closed hC_convex

local notation "hD_gamma" =>
  indicator_mem_gammaZero_of_nonempty_isClosed_convex
    (nonempty_of_zero_mem_sri_image_sub_right C D L hsri) hD_closed hD_convex

local notation "hD_cheb" =>
  isChebyshev_of_nonempty_isClosed_convex
    (nonempty_of_zero_mem_sri_image_sub_right C D L hsri) hD_closed hD_convex

local notation "P_C" => P[C, hC_cheb]
local notation "P_D" => P[D, hD_cheb]

/-- Helper for Example 28.18: Moreau's decomposition for the indicator of `D`, in the form
`Prox_(γ σ_D) w = w - γ P_D(γ⁻¹ w)`. -/
private lemma prox_conjugate_indicator_eq_sub_projection (γ : PosReal) (w : K) :
    Prox[γ, (ι[D])∗[hD_gamma], gammaZeroConjugate_mem_gammaZero hD_gamma] w =
      w - (γ : ℝ) • P_D ((γ : ℝ)⁻¹ • w) := by
  -- Scaling does not change an indicator, so its scaled proximity operator is the projection.
  have hscaled : (γ⁻¹ : PosReal) • ι[D] = ι[D] := by
    funext y
    apply Subtype.ext
    change ((((γ⁻¹ : PosReal) : ℝ) : EReal) * (ι[D] y : EReal)) = (ι[D] y : EReal)
    by_cases hy : y ∈ D
    · simp [ERealFunction.indicator, hy]
    · simpa [ERealFunction.indicator, hy] using
        (EReal.coe_mul_top_of_pos (γ⁻¹ : PosReal).2 :
          (((γ⁻¹ : PosReal) : ℝ) : EReal) * ⊤ = ⊤)
  have hprox : ∀ y : K, Prox[(γ⁻¹ : PosReal), ι[D], hD_gamma] y = P_D y := by
    intro y
    have hunit : IsProxPoint (ι[D]) y (P_D y) := by
      rw [← proximityOperator_indicator_eq_projectionPoint_of_nonempty_isClosed_convex
        (nonempty_of_zero_mem_sri_image_sub_right C D L hsri) hD_closed hD_convex]
      exact proximityOperator_isProxPoint (ι[D])
        (hasUniqueProxPoint_of_mem_gammaZero (ι[D]) hD_gamma) y
    refine (eq_proximityOperator_of_isProxPoint ((γ⁻¹ : PosReal) • ι[D])
      (hasUniqueProxPoint_of_mem_gammaZero ((γ⁻¹ : PosReal) • ι[D])
        (smul_mem_gammaZero (ι[D]) hD_gamma (γ⁻¹ : PosReal))) ?_).symm
    rwa [hscaled]
  have hγ : (γ : ℝ) ≠ 0 := γ.2.ne'
  have hmoreau := conjugate_scaledProx_eq_inv_smul_sub_scaledProx (ι[D]) hD_gamma
    (γ⁻¹ : PosReal) ((γ : ℝ)⁻¹ • w)
  have hinv : (((γ⁻¹ : PosReal) : ℝ))⁻¹ = (γ : ℝ) := by
    change ((γ : ℝ)⁻¹)⁻¹ = _
    rw [inv_inv]
  rw [hprox, hinv, smul_smul, mul_inv_cancel₀ hγ, one_smul, inv_inv, smul_sub, smul_smul,
    mul_inv_cancel₀ hγ, one_smul] at hmoreau
  exact hmoreau

/-- Helper for Example 28.18: for `φ = ι[C]`, `ψ = ι[D]`, and `r = 0`, the dual objective of
Proposition 28.16 is the dual objective `(28.69)`. -/
private lemma dualObjective_indicator_eq_bestApproximationDualObjective :
    proximalCompositeDualObjective (ι[C]) (ι[D]) hD_gamma z (0 : K) L =
      bestApproximationDualObjective C D z L := by
  have henv : ∀ x : H, ({}^[(1 : PosReal)] ι[C]) x =
      (((1 / 2 : ℝ) * Metric.infDist x C ^ (2 : ℕ) : ℝ) : EReal) := by
    intro x
    obtain ⟨y, hy⟩ := nonempty_of_zero_mem_sri_image_sub_left C D L hsri
    have hne : Metric.infEDist x C ≠ ⊤ :=
      ne_top_of_le_ne_top (edist_ne_top x y) (Metric.infEDist_le_edist_of_mem hy)
    have hcoe : (Metric.infEDist x C : EReal) = ((Metric.infDist x C : ℝ) : EReal) := by
      rw [Metric.infDist, ← EReal.toReal_coe_ennreal, EReal.coe_toReal
        (by simpa using hne) (EReal.coe_ennreal_ne_bot _)]
    refine (congrFun (indicator_moreauEnvelope_eq_scaled_sq_infEDist C (1 : PosReal)) x).trans ?_
    change (Metric.infEDist x C : EReal) ^ 2 / (((2 : ℝ) : EReal) * ((1 : ℝ) : EReal)) = _
    rw [hcoe, ← EReal.coe_mul, ← EReal.coe_pow, ← EReal.coe_div]
    congr 1
    ring
  funext v
  change ((((1 / 2 : ℝ) * ‖z - L.adjoint v‖ ^ 2 : ℝ) : EReal) -
      ({}^[(1 : PosReal)] ι[C]) (z - L.adjoint v)) + ((ι[D])∗[hD_gamma] v : EReal) +
        ((⟪v, (0 : K)⟫_ℝ : ℝ) : EReal) = bestApproximationDualObjective C D z L v
  rw [henv, inner_zero_right, EReal.coe_zero, add_zero, gammaZeroConjugate_apply,
    conjugate_indicator_eq_supportFunction]
  rfl

/-- A pair of sequences `x` and `v` satisfies the primal-dual projection recursion `(28.70)` for
the best-approximation problem attached to `C`, `D`, `z`, `L`, `γ`, `λ`, and `v0`. -/
structure IsBestApproximationPrimalDualOrbit
    (γ : PosReal) (lam : ℝ) (v0 : K) (x : ℕ → H) (v : ℕ → K) : Prop where
  /-- The dual orbit starts at the prescribed point `v0`. -/
  v_zero : v 0 = v0
  /-- The primal update is `x_n = P_C(z - L^* v_n)`. -/
  x_eq : ∀ n : ℕ, x n = P_C (z - L.adjoint (v n))
  /-- The dual update is
  `v_(n+1) = v_n + γ λ (L x_n - P_D(γ⁻¹ v_n + L x_n))`. -/
  v_succ_eq : ∀ n : ℕ,
    v (n + 1) =
      v n +
        (((γ : ℝ) * lam) •
          (L (x n) - P_D (((γ : ℝ)⁻¹ • v n) + L (x n))))

local notation "BestApproximationPrimalDualOrbit" =>
  IsBestApproximationPrimalDualOrbit
    hC_closed hC_convex hD_closed hD_convex z L hsri

namespace IsBestApproximationPrimalDualOrbit

/-- The recursion `(28.70)` is the constant-relaxation specialization of the Proposition 28.16
orbit with `φ = ι[C]`, `ψ = ι[D]`, and `r = 0`. -/
theorem toIsProximalCompositePrimalDualOrbit
    {γ : PosReal} {lam : ℝ} {v0 : K} {x : ℕ → H} {v : ℕ → K}
    (hOrbit : BestApproximationPrimalDualOrbit γ lam v0 x v) :
    IsProximalCompositePrimalDualOrbit
      hC_gamma hD_gamma z (0 : K) L γ (fun _ : ℕ ↦ lam) v0 x v := by
  refine ⟨hOrbit.v_zero, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hOrbit.x_eq n]
    exact (congrFun (proximityOperator_indicator_eq_projectionPoint_of_nonempty_isClosed_convex
      (nonempty_of_zero_mem_sri_image_sub_left C D L hsri) hC_closed hC_convex) _).symm
  · have hγ : (γ : ℝ) ≠ 0 := γ.2.ne'
    rw [hOrbit.v_succ_eq n, sub_zero, prox_conjugate_indicator_eq_sub_projection hD_closed
      hD_convex L hsri, smul_add, smul_smul, inv_mul_cancel₀ hγ, one_smul, mul_comm, mul_smul,
      smul_sub]
    congr 2
    abel

end IsBestApproximationPrimalDualOrbit

include hD_closed hD_convex in
/-- Internal bridge for Example 28.18: the source-facing primal argmin set is the singleton
projection point selected by any dual minimizer, matching the Chapter 19 best-approximation
surface. -/
private theorem bestApproximationPrimalArgmin_eq_singleton_projection_of_mem_dualArgmin
    {vbar : K} (hvbar : vbar ∈ Argmin (bestApproximationDualObjective C D z L)) :
    Argmin[bestApproximationFeasibleSet C D L] (bestApproximationPrimalObjective z) =
      ({P_C (z - L.adjoint vbar)} : Set H) :=
  argminOn_norm_eq_singleton_projectionPoint_of_mem_dualArgmin hC_closed hC_convex
    hD_closed hD_convex z L hsri hvbar

/-- Helper for Example 28.18: both parts of Proposition 28.16, read for `φ = ι[C]`, `ψ = ι[D]`,
`r = 0`, and a constant relaxation parameter, at one dual solution. -/
private lemma exists_dualLimit_and_primal_tendsto
    (γ : PosReal) (hγ : (γ : ℝ) < 2 / ‖L‖ ^ (2 : ℕ))
    (lam : ℝ) (hlam : lam ∈ Set.Ioo (0 : ℝ) (proximalCompositePrimalDualRelaxationBound γ L))
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit : BestApproximationPrimalDualOrbit γ lam v0 x v) :
    ∃ vbar ∈ Argmin (bestApproximationDualObjective C D z L),
      Argmin[bestApproximationFeasibleSet C D L] (bestApproximationPrimalObjective z) =
          ({P_C (z - L.adjoint vbar)} : Set H) ∧
        Tendsto (fun n : ℕ ↦ toWeakSpace ℝ K (v n)) atTop (𝓝 (toWeakSpace ℝ K vbar)) ∧
        Tendsto x atTop (𝓝 (P_C (z - L.adjoint vbar))) := by
  have hsri' : (0 : K) ∈ Set.strongRelativeInterior
      (L '' effectiveDomain (ι[C]) - effectiveDomain (ι[D])) := by
    rwa [effectiveDomain_indicator, effectiveDomain_indicator]
  have hinf : 0 < sInf (Set.range fun _ : ℕ ↦ lam) := by
    rw [Set.range_const, csInf_singleton]
    exact hlam.1
  have hsup : sSup (Set.range fun _ : ℕ ↦ lam) <
      proximalCompositePrimalDualRelaxationBound γ L := by
    rw [Set.range_const, csSup_singleton]
    exact hlam.2
  have hOrbit' := hOrbit.toIsProximalCompositePrimalDualOrbit
  obtain ⟨xbar, -, vbar, hvbar, hsingle, hweak, hxv⟩ :=
    proximalCompositePrimalDual_exists_weakDualLimit hC_gamma hD_gamma z (0 : K) L hsri' γ hγ
      (fun _ ↦ lam) (fun _ ↦ hlam) hinf hsup v0 hOrbit'
  obtain ⟨xbar', -, hsingle', hstrong⟩ :=
    proximalCompositePrimalDual_exists_strongPrimalLimit hC_gamma hD_gamma z (0 : K) L hsri' γ hγ
      (fun _ ↦ lam) (fun _ ↦ hlam) hinf hsup v0 hOrbit'
  have hxx : xbar' = xbar := Set.singleton_injective (hsingle'.symm.trans hsingle)
  have hprox : Prox[ι[C], hC_gamma] = P_C :=
    proximityOperator_indicator_eq_projectionPoint_of_nonempty_isClosed_convex
      (nonempty_of_zero_mem_sri_image_sub_left C D L hsri) hC_closed hC_convex
  rw [dualObjective_indicator_eq_bestApproximationDualObjective hD_closed hD_convex z L hsri]
    at hvbar
  refine ⟨vbar, hvbar, ?_, hweak, ?_⟩
  · exact bestApproximationPrimalArgmin_eq_singleton_projection_of_mem_dualArgmin hC_closed
      hC_convex hD_closed hD_convex z L hsri hvbar
  · rwa [← hprox, ← hxv, ← hxx]

/-- Example 28.18 (1): let `C` and `D` be closed convex subsets of real Hilbert spaces, let
`z ∈ H`, and let `L : H →L[ℝ] K` satisfy `0 ∈ sri (L '' C - D)`. Let `γ ∈ ]0, 2 / ‖L‖²[`, set
`δ = 2 - γ ‖L‖² / 2`, let `λ ∈ ]0, δ[`, and let `(x, v)` satisfy `(28.70)`. Then `v_n`
converges weakly to a minimizer `vbar` of the dual objective `(28.69)`, and the unique primal
solution `xbar` of `(28.68)` satisfies `xbar = P_C(z - L^* vbar)`. -/
theorem bestApproximationPrimalDual_exists_weakDualLimit
    (γ : PosReal) (hγ : (γ : ℝ) < 2 / ‖L‖ ^ (2 : ℕ))
    (lam : ℝ) (hlam : lam ∈ Set.Ioo (0 : ℝ) (proximalCompositePrimalDualRelaxationBound γ L))
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit : BestApproximationPrimalDualOrbit γ lam v0 x v) :
    ∃ vbar ∈ Argmin (bestApproximationDualObjective C D z L),
      ∃ xbar ∈
          Argmin[bestApproximationFeasibleSet C D L] (bestApproximationPrimalObjective z) ∩
            ({P_C (z - L.adjoint vbar)} : Set H),
        Tendsto (fun n : ℕ ↦ toWeakSpace ℝ K (v n)) atTop (𝓝 (toWeakSpace ℝ K vbar)) := by
  obtain ⟨vbar, hvbar, hsingle, hweak, -⟩ := exists_dualLimit_and_primal_tendsto hC_closed
    hC_convex hD_closed hD_convex z L hsri γ hγ lam hlam v0 hOrbit
  exact ⟨vbar, hvbar, _, ⟨by rw [hsingle]; exact Set.mem_singleton _, Set.mem_singleton _⟩, hweak⟩

/-- Example 28.18 (2): under the hypotheses of Example 28.18, the primal solution of `(28.68)`
is unique. -/
theorem bestApproximationPrimalDual_primalArgmin_singleton
    (γ : PosReal) (hγ : (γ : ℝ) < 2 / ‖L‖ ^ (2 : ℕ))
    (lam : ℝ) (hlam : lam ∈ Set.Ioo (0 : ℝ) (proximalCompositePrimalDualRelaxationBound γ L))
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit : BestApproximationPrimalDualOrbit γ lam v0 x v) :
    ∃ xbar ∈ Argmin[bestApproximationFeasibleSet C D L] (bestApproximationPrimalObjective z),
      Argmin[bestApproximationFeasibleSet C D L] (bestApproximationPrimalObjective z) =
        ({xbar} : Set H) := by
  obtain ⟨vbar, -, hsingle, -, -⟩ := exists_dualLimit_and_primal_tendsto hC_closed
    hC_convex hD_closed hD_convex z L hsri γ hγ lam hlam v0 hOrbit
  exact ⟨_, by rw [hsingle]; exact Set.mem_singleton _, hsingle⟩

/-- Example 28.18 (3): under the hypotheses of Example 28.18, the primal iterates `(x_n)`
converge strongly to the unique minimizer `xbar` of `(28.68)`. -/
theorem bestApproximationPrimalDual_exists_strongPrimalLimit
    (γ : PosReal) (hγ : (γ : ℝ) < 2 / ‖L‖ ^ (2 : ℕ))
    (lam : ℝ) (hlam : lam ∈ Set.Ioo (0 : ℝ) (proximalCompositePrimalDualRelaxationBound γ L))
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit : BestApproximationPrimalDualOrbit γ lam v0 x v) :
    ∃ xbar ∈ Argmin[bestApproximationFeasibleSet C D L] (bestApproximationPrimalObjective z),
      Argmin[bestApproximationFeasibleSet C D L] (bestApproximationPrimalObjective z) =
          ({xbar} : Set H) ∧
        Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨vbar, -, hsingle, -, hstrong⟩ := exists_dualLimit_and_primal_tendsto hC_closed
    hC_convex hD_closed hD_convex z L hsri γ hγ lam hlam v0 hOrbit
  exact ⟨_, by rw [hsingle]; exact Set.mem_singleton _, hsingle, hstrong⟩

end BestApproximationPrimalDualAlgorithm

end ERealFunction
