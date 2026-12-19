/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.PrimalDualGap

open Filter

universe u v

/- Lemma 3.1.24 lies in the chapter's primal-dual gap domain.

Primary domain:
- stagewise primal-dual gap bounds from certificate maxima and weak duality

Sampled owner-style declarations:
- `ReasLib.Optimization.Duality.decomposition_mem_Icc_and_gap_le`, the
  generic closed-interval estimate for one primal-dual gap value;
- `weighted_decomposition_mem_Icc_of_certificate_max` in
  `Chap03/Lemma_3_24`, the neighboring source-facing max-attainment specialization of that
  interval owner;
- `weighted_decomposition_mem_Icc_of_certificate_sSup` in
  `Chap03/Lemma_3_24`, the corresponding canonical `sSup` companion theorem;
- `IsGreatest.csSup_eq` in mathlib, the canonical bridge from an explicit maximum-attainment
  statement to the corresponding supremum equality.

Best owner abstraction:
- source-facing: the stagewise primal-dual interval bound under an attained certificate maximum
  `δMax N`;
- core/canonical: `ReasLib.Optimization.Duality.decomposition_mem_Icc_and_gap_le`;
- bridge/view: the canonical `sSup (δ N '' P)` reformulations obtained from `(hδMax N).csSup_eq`.

Primitive data:
- the certificate family `δ`
- the set `P`
- the scalar sequences `hatf`, `uHat`, `r`
- the comparison values `fStar`, `φStar`
- the source-facing maximum values `δMax`

Derived API:
- the local primal comparison `fStar ≤ hatf N`
- the stagewise dual comparison `φ (uHat N) ≤ φStar`
- weak duality `φStar ≤ fStar`
- the canonical supremum view `sSup (δ N '' P)` of the attained maxima

Source/core/bridge triage:
- source-facing: the textbook stagewise estimate and its convergence consequence expressed through
  an attained maximum `δMax N`;
- core/canonical: `ReasLib.Optimization.Duality.decomposition_mem_Icc_and_gap_le`
- bridge/view: the companion `sSup` interval and convergence reformulations

The attained-maximum statement specializes the shared decomposition bound. The `sSup`
formulations express the stagewise estimate and convergence using the certificate supremum. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_24.lean
Lemma 3.1.24. An attained certificate maximum bounded by the residual controls the
stagewise primal-dual gap and the interval containing the sum of the deviations. -/
#check (_root_.ReasLib.Optimization.Duality.decomposition_mem_Icc_and_gap_le_of_certificate_max :
    ∀ {E : Type u} {U : Type v} {P : Set E}
      (δ : ℕ → E → ℝ) (hatf : ℕ → ℝ) (φ : U → ℝ) (uHat : ℕ → U)
      (fStar φStar : ℝ) (r : ℕ → ℝ)
      (_h_primal_lower : ∀ N, fStar ≤ hatf N)
      (_h_dual_upper_uHat : ∀ N, φ (uHat N) ≤ φStar)
      (_h_weak_duality : φStar ≤ fStar)
      (δMax : ℕ → ℝ)
      (_hδMax : ∀ N, IsGreatest (δ N '' P) (δMax N))
      (_h_gap_le_δMax : ∀ N, hatf N - φ (uHat N) ≤ δMax N)
      (_h_δMax_le : ∀ N, δMax N ≤ r N)
      (N : ℕ),
        (hatf N - fStar) + (φStar - φ (uHat N)) ∈ Set.Icc 0 (hatf N - φ (uHat N)) ∧
          hatf N - φ (uHat N) ≤ r N)

#check (_root_.ReasLib.Optimization.Duality.decomposition_mem_Icc_and_gap_le_of_certificate_sSup :
    ∀ {E : Type u} {U : Type v} {P : Set E}
      (δ : ℕ → E → ℝ) (hatf : ℕ → ℝ) (φ : U → ℝ) (uHat : ℕ → U)
      (fStar φStar : ℝ) (r : ℕ → ℝ)
      (_h_primal_lower : ∀ N, fStar ≤ hatf N)
      (_h_dual_upper_uHat : ∀ N, φ (uHat N) ≤ φStar)
      (_h_weak_duality : φStar ≤ fStar)
      (_h_gap_le_sSup_delta : ∀ N, hatf N - φ (uHat N) ≤ sSup (δ N '' P))
      (_h_sSup_delta_le : ∀ N, sSup (δ N '' P) ≤ r N)
      (N : ℕ),
        (hatf N - fStar) + (φStar - φ (uHat N)) ∈ Set.Icc 0 (hatf N - φ (uHat N)) ∧
          hatf N - φ (uHat N) ≤ r N)

#check (_root_.ReasLib.Optimization.Duality.gap_tendsto_zero_of_certificate_sSup :
    ∀ {E : Type u} {U : Type v} {P : Set E}
      (δ : ℕ → E → ℝ) (hatf : ℕ → ℝ) (φ : U → ℝ) (uHat : ℕ → U)
      (fStar φStar : ℝ) (r : ℕ → ℝ)
      (_h_primal_lower : ∀ N, fStar ≤ hatf N)
      (_h_dual_upper_uHat : ∀ N, φ (uHat N) ≤ φStar)
      (_h_weak_duality : φStar ≤ fStar)
      (_h_gap_le_sSup_delta : ∀ N, hatf N - φ (uHat N) ≤ sSup (δ N '' P))
      (_h_sSup_delta_le : ∀ N, sSup (δ N '' P) ≤ r N)
      (_hr_tendsto : Tendsto r atTop (nhds 0)),
        Tendsto (fun N ↦ hatf N - φ (uHat N)) atTop (nhds 0))

#check (_root_.ReasLib.Optimization.Duality.gap_tendsto_zero_of_certificate_max :
    ∀ {E : Type u} {U : Type v} {P : Set E}
      (δ : ℕ → E → ℝ) (hatf : ℕ → ℝ) (φ : U → ℝ) (uHat : ℕ → U)
      (fStar φStar : ℝ) (r : ℕ → ℝ)
      (_h_primal_lower : ∀ N, fStar ≤ hatf N)
      (_h_dual_upper_uHat : ∀ N, φ (uHat N) ≤ φStar)
      (_h_weak_duality : φStar ≤ fStar)
      (δMax : ℕ → ℝ)
      (_hδMax : ∀ N, IsGreatest (δ N '' P) (δMax N))
      (_h_gap_le_δMax : ∀ N, hatf N - φ (uHat N) ≤ δMax N)
      (_h_δMax_le : ∀ N, δMax N ≤ r N)
      (_hr_tendsto : Tendsto r atTop (nhds 0)),
        Tendsto (fun N ↦ hatf N - φ (uHat N)) atTop (nhds 0))
