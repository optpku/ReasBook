/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.WeightedPrimalDualGap

/- Proposition 7.30 lies in the finite weighted-average / logarithmic primal-dual gap domain.

Sampled owner-style declarations:
- `Finset.centerMass` in mathlib's convex-combination API, the canonical owner of weighted finite
  averages;
- `Finset.centroid` in mathlib's affine-space API, the equal-weight specialization of
  `Finset.centerMass`;
- `Finset.centroid_eq_centerMass`, the bridge identifying the arithmetic mean with the canonical
  center-of-mass owner;
- `Real.log_le_iff_le_exp`, the canonical logarithm-to-exponential comparison used in the final
  estimate.

Best owner abstraction:
- source-facing: Proposition 7.30's primal-dual efficiency estimate;
- core/canonical: `Finset.centroid` for the primal arithmetic mean and `Finset.centerMass` for the
  inverse-`ψ` weighted dual average;
- bridge/view: the logarithmic hypothesis rewritten as an exponential bound.

Primitive data:
- the iterate family `x : Fin (k + 1) → P`;
- the positive objective `ψ` and positive dual objective `ψStar`;
- the dual-point assignment `u`.

Derived API:
- the canonical primal aggregate `barx`;
- the canonical dual aggregate `barU`;
- the exponential lower bound obtained from the logarithmic gap inequality.

The previous file stored all three aggregates as separate public definitions even though they are
exact instances of the mathlib owners `Finset.centroid` and `Finset.centerMass`. This refinement
deletes those duplicate wrappers and states the proposition directly on the owner abstractions.
The auxiliary witness `barx : P` is also removed from the theorem surface: the primal aggregate is
intrinsic, so the only required source-facing input is its membership in `P`.
-/

-- Proof sketch: the logarithmic hypothesis is `log (ψ⋆(barU) / ψ(barx)) ≤ ellStar / Sk`.
-- Apply `Real.log_le_iff_le_exp` to bound the ratio by `exp (ellStar / Sk)`, then divide by the
-- positive factor `exp (ellStar / Sk)` and rewrite with `Real.exp_neg`.

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_30.lean
Proposition 7.30 gives a lower bound for the primal objective at the arithmetic mean
of the iterates in terms of the dual objective at their inverse-ψ weighted dual mean.
-/
#check (_root_.ReasLib.Optimization.Duality.primal_value_ge_of_weighted_log_gap :
  ∀ {E : Type u} {E₁ : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E₁] [Module ℝ E₁] {P : Set E} {Ω : Set E₁}
    (ψ : P → {r : ℝ // 0 < r}) (u : P → E₁) (ψStar : Ω → {r : ℝ // 0 < r})
    {k : ℕ} (x : Fin (k + 1) → P)
    (hbarx_mem : Finset.univ.centroid ℝ (fun i ↦ (x i : E)) ∈ P)
    (hbarU_mem :
      Finset.univ.centerMass (fun i ↦ (ψ (x i) : ℝ)⁻¹) (fun i ↦ u (x i)) ∈ Ω)
    {Sk ellStar : ℝ},
    ellStar / Sk ≥
      Real.log
        ((ψStar ⟨Finset.univ.centerMass (fun i ↦ (ψ (x i) : ℝ)⁻¹) (fun i ↦ u (x i)),
            hbarU_mem⟩ : ℝ) /
          (ψ ⟨Finset.univ.centroid ℝ (fun i ↦ (x i : E)), hbarx_mem⟩ : ℝ)) →
    (ψ ⟨Finset.univ.centroid ℝ (fun i ↦ (x i : E)), hbarx_mem⟩ : ℝ) ≥
      (ψStar ⟨Finset.univ.centerMass (fun i ↦ (ψ (x i) : ℝ)⁻¹) (fun i ↦ u (x i)),
        hbarU_mem⟩ : ℝ) * Real.exp (-ellStar / Sk))
