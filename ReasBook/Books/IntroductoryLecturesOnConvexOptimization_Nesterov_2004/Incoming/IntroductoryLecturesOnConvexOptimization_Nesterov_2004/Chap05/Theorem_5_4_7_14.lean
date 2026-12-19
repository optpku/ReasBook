/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_7_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_7_17
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_7_13

-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators Gradient MonomialXi StandardSimplex
open EuclideanSpace (positiveOrthant)

noncomputable section

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Xₙ" => positiveOrthant n

/-- The posynomial with positive weights on the strict positive orthant. -/
def posynomialXi
    (n m : ℕ)
    (α : Fin m → Set.Ioi (0 : ℝ))
    (a : Fin m → Δ[n]) :
    positiveOrthant n → ℝ :=
  ∑ k : Fin m, (α k : ℝ) • ξ_[(a k)]

/-- Evaluating `posynomialXi n m α a` at a positive vector gives the textbook sum formula. -/
@[simp] theorem posynomialXi_apply
    (n m : ℕ)
    (α : Fin m → Set.Ioi (0 : ℝ))
    (a : Fin m → Δ[n])
    (x : positiveOrthant n) :
    posynomialXi n m α a x =
      ∑ k : Fin m, (α k : ℝ) * ξ_[(a k)] x := by
  simp [posynomialXi, smul_eq_mul]

/-- Restricting the canonical ambient finite sum of monomial terms to the strict positive orthant
recovers the source-facing posynomial `posynomialXi n m α a`. -/
@[simp] theorem sum_smul_ambientMonomialXi_eq_posynomialXi
    (n m : ℕ)
    (α : Fin m → Set.Ioi (0 : ℝ))
    (a : Fin m → Δ[n])
    (x : positiveOrthant n) :
    (∑ k : Fin m, (α k : ℝ) • ambientMonomialXi (a k)) x = posynomialXi n m α a x := by
  simp [posynomialXi, smul_eq_mul]

/-- Theorem 5.4.7.14: the posynomial
`ξ(x) = \sum_{k=1}^m α_k x^{a_k}` with positive coefficients and simplex exponents is
`1`-compatible with the logarithmic barrier
`F(x) = -\sum_{i=1}^n \log x^{(i)}` on the positive orthant `\mathbb{R}^n_{++}`. -/
theorem posynomialXi_isOneCompatibleWith_positiveOrthantLogarithmicBarrier
    (m : ℕ)
    (α : Fin m → Set.Ioi (0 : ℝ))
    (a : Fin m → Δ[n]) :
    IsBetaCompatibleWith
      (positiveOrthant n)
      (ConvexCone.positive ℝ ℝ)
      (standardLogarithmicBarrierAmbient n)
      (1 : NNReal)
      (∑ k : Fin m, (α k : ℝ) • ambientMonomialXi (a k)) := by
  apply IsBetaCompatibleWith.iff_canonical.mpr
  induction m with
  | zero =>
    have hs := standardLogarithmicBarrierAmbient_isSelfConcordantBarrierOn_positiveOrthant
      (n := n)
    have ho := hs.toIsStandardSelfConcordantOn.isOpen_domain
    have hne : (interior (Xₙ : Set Eₙ)).Nonempty := by
      rw [ho.interior_eq]
      refine ⟨WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)), ?_⟩
      rw [EuclideanSpace.mem_positiveOrthant_iff]
      exact fun _ => zero_lt_one
    rw [Finset.sum_of_isEmpty]
    apply ConvexAnalysis.IsBetaCompatibleWith.const hs.toIsStandardSelfConcordantOn.convex_domain
      hne le_rfl _ _ 0
    · rw [ho.interior_eq]
      exact ⟨n, IsSelfConcordantBarrierOnWith.iff_canonical.mp hs⟩
    · exact (le_refl (0 : ℝ))
  | succ m ih =>
    have hhead := (IsBetaCompatibleWith.iff_canonical.mp
      (monomial_isOneCompatibleWith_positiveOrthantLogarithmicBarrier (a 0))).smul
        (⟨(α 0 : ℝ), (α 0).2.le⟩ : NNReal)
    have htail := ih (fun k => α k.succ) (fun k => a k.succ)
    simpa only [Fin.sum_univ_succ, NNReal.smul_def, NNReal.coe_mk] using! hhead.add htail
end
