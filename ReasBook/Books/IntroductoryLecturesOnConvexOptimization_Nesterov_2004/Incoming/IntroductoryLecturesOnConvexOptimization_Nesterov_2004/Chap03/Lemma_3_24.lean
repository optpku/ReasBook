/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.WeightedPrimalDualGap

open scoped BigOperators
open Filter ReasLib.Optimization.Duality

universe u v

/- The lower value at each stage is the infimum of the kernel on the feasible set at the
weighted dual average. The finite weighted certificate controls the difference between
the sampled aggregate and this lower value via the supremum of its image. Its attained
maximum gives the interval estimate for the sum of the primal and dual deviations.
The boundedness and comparison assumptions concern the slices at the averaged dual
points used in the gap. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_24.lean
Lemma 3.24. The attained certificate maxima bound the weighted primal-dual gap and give
the interval estimate for the sum of the primal and dual deviations at every stage. -/
#check (_root_.ReasLib.Optimization.Duality.weighted_decomposition_mem_Icc_of_certificate_max :
    ∀ {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [AddCommGroup U] [Module ℝ U] {P : Set E} {ψ : E → U → ℝ} {g : E → E}
      (y : ∀ N : ℕ, Fin (N + 1) → E) (u : ∀ N : ℕ, Fin (N + 1) → U)
      (α : ∀ N : ℕ, Fin (N + 1) → ℝ)
      (r : ℕ → ℝ)
      (_hP_nonempty : P.Nonempty)
      (_hlower_bddBelow : ∀ N : ℕ, BddBelow ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P))
      (_hα_nonneg : ∀ N : ℕ, ∀ k, 0 ≤ α N k)
      (_hα_sum_one : ∀ N : ℕ, ∑ k, α N k = 1)
      (_hsubgradient_uHat : ∀ N : ℕ, ∀ (k : Fin (N + 1)) (x : E), x ∈ P →
        ψ (y N k) (Finset.univ.centerMass (α N) (u N)) - ψ x (Finset.univ.centerMass (α N) (u N)) ≤
          inner ℝ (g (y N k)) (y N k - x))
      (_haggregate : ∀ N : ℕ, dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) ≤
        ∑ k, α N k * ψ (y N k) (Finset.univ.centerMass (α N) (u N)))
      (fStar φStar : ℝ)
      (_h_primal_lower : ∀ N : ℕ, fStar ≤ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)))
      (_h_dual_upper_uHat : ∀ N : ℕ,
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ φStar)
      (_h_weak_duality : φStar ≤ fStar)
      (δMax : ℕ → ℝ)
      (_hδMax : ∀ N, IsGreatest (gapFunctionCertificate (y N) (α N) g '' P) (δMax N))
      (_hδMax_le : ∀ N, δMax N ≤ r N),
      ∀ N,
        (dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) - fStar) +
          (φStar - sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) ∈
            Set.Icc 0 (dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
              sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) ∧
          dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
            sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ r N)

#check (_root_.ReasLib.Optimization.Duality.weighted_gap_le_certificate_sSup :
    ∀ {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [AddCommGroup U] [Module ℝ U] {P : Set E} {ψ : E → U → ℝ} {g : E → E}
      (y : ∀ N : ℕ, Fin (N + 1) → E) (u : ∀ N : ℕ, Fin (N + 1) → U)
      (α : ∀ N : ℕ, Fin (N + 1) → ℝ)
      (_hP_nonempty : P.Nonempty)
      (_hlower_bddBelow : ∀ N : ℕ, BddBelow ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P))
      (_hα_nonneg : ∀ N : ℕ, ∀ k, 0 ≤ α N k)
      (_hα_sum_one : ∀ N : ℕ, ∑ k, α N k = 1)
      (_hsubgradient_uHat : ∀ N : ℕ, ∀ (k : Fin (N + 1)) (x : E), x ∈ P →
        ψ (y N k) (Finset.univ.centerMass (α N) (u N)) - ψ x (Finset.univ.centerMass (α N) (u N)) ≤
          inner ℝ (g (y N k)) (y N k - x))
      (_haggregate : ∀ N : ℕ, dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) ≤
        ∑ k, α N k * ψ (y N k) (Finset.univ.centerMass (α N) (u N)))
      (_hδ_bddAbove : ∀ N, BddAbove (gapFunctionCertificate (y N) (α N) g '' P)),
      ∀ N,
        dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
              sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤
            sSup (gapFunctionCertificate (y N) (α N) g '' P))

#check (_root_.ReasLib.Optimization.Duality.weighted_gap_le_of_certificate_bound :
    ∀ {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [AddCommGroup U] [Module ℝ U] {P : Set E} {ψ : E → U → ℝ} {g : E → E}
      (y : ∀ N : ℕ, Fin (N + 1) → E) (u : ∀ N : ℕ, Fin (N + 1) → U)
      (α : ∀ N : ℕ, Fin (N + 1) → ℝ)
      (r : ℕ → ℝ)
      (_hP_nonempty : P.Nonempty)
      (_hlower_bddBelow : ∀ N : ℕ, BddBelow ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P))
      (_hα_nonneg : ∀ N : ℕ, ∀ k, 0 ≤ α N k)
      (_hα_sum_one : ∀ N : ℕ, ∑ k, α N k = 1)
      (_hsubgradient_uHat : ∀ N : ℕ, ∀ (k : Fin (N + 1)) (x : E), x ∈ P →
        ψ (y N k) (Finset.univ.centerMass (α N) (u N)) - ψ x (Finset.univ.centerMass (α N) (u N)) ≤
          inner ℝ (g (y N k)) (y N k - x))
      (_haggregate : ∀ N : ℕ, dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) ≤
        ∑ k, α N k * ψ (y N k) (Finset.univ.centerMass (α N) (u N)))
      (_hdelta : ∀ N (x : E), x ∈ P → gapFunctionCertificate (y N) (α N) g x ≤ r N),
      ∀ N,
        dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
            sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ r N)

#check (_root_.ReasLib.Optimization.Duality.weighted_decomposition_mem_Icc_of_certificate_sSup :
    ∀ {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [AddCommGroup U] [Module ℝ U] {P : Set E} {ψ : E → U → ℝ} {g : E → E}
      (y : ∀ N : ℕ, Fin (N + 1) → E) (u : ∀ N : ℕ, Fin (N + 1) → U)
      (α : ∀ N : ℕ, Fin (N + 1) → ℝ)
      (r : ℕ → ℝ)
      (_hP_nonempty : P.Nonempty)
      (_hlower_bddBelow : ∀ N : ℕ, BddBelow ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P))
      (_hα_nonneg : ∀ N : ℕ, ∀ k, 0 ≤ α N k)
      (_hα_sum_one : ∀ N : ℕ, ∑ k, α N k = 1)
      (_hsubgradient_uHat : ∀ N : ℕ, ∀ (k : Fin (N + 1)) (x : E), x ∈ P →
        ψ (y N k) (Finset.univ.centerMass (α N) (u N)) - ψ x (Finset.univ.centerMass (α N) (u N)) ≤
          inner ℝ (g (y N k)) (y N k - x))
      (_haggregate : ∀ N : ℕ, dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) ≤
        ∑ k, α N k * ψ (y N k) (Finset.univ.centerMass (α N) (u N)))
      (fStar φStar : ℝ)
      (_h_primal_lower : ∀ N : ℕ, fStar ≤ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)))
      (_h_dual_upper_uHat : ∀ N : ℕ,
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ φStar)
      (_h_weak_duality : φStar ≤ fStar)
      (_hδ_bddAbove : ∀ N, BddAbove (gapFunctionCertificate (y N) (α N) g '' P))
      (_hδ_le : ∀ N, sSup (gapFunctionCertificate (y N) (α N) g '' P) ≤ r N),
      ∀ N,
        (dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) - fStar) +
          (φStar - sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) ∈
            Set.Icc 0 (dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
              sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) ∧
          dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
            sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ r N)

#check (_root_.ReasLib.Optimization.Duality.weighted_gap_nonneg_le_of_certificate_bound :
    ∀ {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [AddCommGroup U] [Module ℝ U] {P : Set E} {ψ : E → U → ℝ} {g : E → E}
      (y : ∀ N : ℕ, Fin (N + 1) → E) (u : ∀ N : ℕ, Fin (N + 1) → U)
      (α : ∀ N : ℕ, Fin (N + 1) → ℝ)
      (r : ℕ → ℝ)
      (_hP_nonempty : P.Nonempty)
      (_hlower_bddBelow : ∀ N : ℕ, BddBelow ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P))
      (_hα_nonneg : ∀ N : ℕ, ∀ k, 0 ≤ α N k)
      (_hα_sum_one : ∀ N : ℕ, ∑ k, α N k = 1)
      (_hsubgradient_uHat : ∀ N : ℕ, ∀ (k : Fin (N + 1)) (x : E), x ∈ P →
        ψ (y N k) (Finset.univ.centerMass (α N) (u N)) - ψ x (Finset.univ.centerMass (α N) (u N)) ≤
          inner ℝ (g (y N k)) (y N k - x))
      (_haggregate : ∀ N : ℕ, dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) ≤
        ∑ k, α N k * ψ (y N k) (Finset.univ.centerMass (α N) (u N)))
      (fStar φStar : ℝ)
      (_h_primal_lower : ∀ N : ℕ, fStar ≤ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)))
      (_h_dual_upper_uHat : ∀ N : ℕ,
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ φStar)
      (_h_weak_duality : φStar ≤ fStar)
      (_hdelta : ∀ N (x : E), x ∈ P → gapFunctionCertificate (y N) (α N) g x ≤ r N),
      ∀ N,
        0 ≤ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
              sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ∧
          dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
            sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ r N)

#check (_root_.ReasLib.Optimization.Duality.weighted_gap_tendsto_zero_of_certificate_bound :
    ∀ {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [AddCommGroup U] [Module ℝ U] {P : Set E} {ψ : E → U → ℝ} {g : E → E}
      (y : ∀ N : ℕ, Fin (N + 1) → E) (u : ∀ N : ℕ, Fin (N + 1) → U)
      (α : ∀ N : ℕ, Fin (N + 1) → ℝ)
      (r : ℕ → ℝ)
      (_hP_nonempty : P.Nonempty)
      (_hlower_bddBelow : ∀ N : ℕ, BddBelow ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P))
      (_hα_nonneg : ∀ N : ℕ, ∀ k, 0 ≤ α N k)
      (_hα_sum_one : ∀ N : ℕ, ∑ k, α N k = 1)
      (_hsubgradient_uHat : ∀ N : ℕ, ∀ (k : Fin (N + 1)) (x : E), x ∈ P →
        ψ (y N k) (Finset.univ.centerMass (α N) (u N)) - ψ x (Finset.univ.centerMass (α N) (u N)) ≤
          inner ℝ (g (y N k)) (y N k - x))
      (_haggregate : ∀ N : ℕ, dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) ≤
        ∑ k, α N k * ψ (y N k) (Finset.univ.centerMass (α N) (u N)))
      (fStar φStar : ℝ)
      (_h_primal_lower : ∀ N : ℕ, fStar ≤ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)))
      (_h_dual_upper_uHat : ∀ N : ℕ,
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ φStar)
      (_h_weak_duality : φStar ≤ fStar)
      (_hdelta : ∀ N (x : E), x ∈ P → gapFunctionCertificate (y N) (α N) g x ≤ r N)
      (_hr_tendsto : Tendsto r atTop (nhds 0)),
      Tendsto (fun N ↦ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
            sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) atTop (nhds 0))
