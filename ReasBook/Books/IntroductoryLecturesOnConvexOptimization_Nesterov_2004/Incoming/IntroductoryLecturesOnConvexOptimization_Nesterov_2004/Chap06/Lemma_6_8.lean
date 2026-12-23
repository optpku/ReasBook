/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Lemma_6_2_3

noncomputable section

open scoped Gradient

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]


/-- Lemma 6.8, corresponding to (6.2.16). At the chosen dual point, the fixed-dual
payoff supports the primal linearization by (6.2.15). The dual value in (6.2.9)
is evaluated at its primal minimizer. The smooth quadratic upper estimate and
the normalized prox inequality (6.2.4) give the other side of the comparison. -/
theorem smoothed_pair_satisfies_excessive_gap_of_linearized_prox_minimizers
    {Q₁ : Set E₁} {fμ₂ : E₁ → ℝ} {φμ₁ : E₂ → ℝ} {d₁ : E₁ → ℝ}
    {x₀ xBar xμ₁uBar : Q₁} {uBar : E₂} {μ₁ Lfμ₂ : ℝ}
    (hconv : ConvexOn ℝ Q₁ fμ₂)
    (hfμ₂_grad :
      HasGradientWithinAt fμ₂ (gradientWithin fμ₂ Q₁ x₀) Q₁ x₀)
    (hbar_min :
      IsMinOn
        (fun x ↦ inner ℝ (gradientWithin fμ₂ Q₁ x₀) x + Lfμ₂ * d₁ x)
        Q₁
        xBar)
    {payoff : E₁ → ℝ}
    (hL : 0 ≤ Lfμ₂)
    (hsmooth : ∀ x ∈ Q₁, fμ₂ x ≤ fμ₂ x₀ +
        inner ℝ (gradientWithin fμ₂ Q₁ x₀) (x - x₀) + (Lfμ₂ / 2) * ‖x - x₀‖^2)
    (hprox : ∀ x ∈ Q₁, ‖x - x₀‖^2 / 2 ≤ d₁ x)
    (hsupport : ∀ x ∈ Q₁, fμ₂ x₀ +
        inner ℝ (gradientWithin fμ₂ Q₁ x₀) (x - x₀) ≤ payoff x)
    (hφμ₁ : φμ₁ uBar = payoff xμ₁uBar + μ₁ * d₁ xμ₁uBar)
    (hμ₁ : Lfμ₂ ≤ μ₁) :
    fμ₂ xBar ≤ φμ₁ uBar := by
  have hbar_min' :
      IsMinOn
        (fun x ↦ inner ℝ (gradientWithin fμ₂ Q₁ x₀) (x - x₀) + Lfμ₂ * d₁ x)
        Q₁
        xBar := by
    simpa [sub_eq_add_neg, inner_add_right, inner_neg_right, add_assoc, add_left_comm, add_comm]
      using
        hbar_min.add (isMinOn_const : IsMinOn
          (fun _ : E₁ ↦ -inner ℝ (gradientWithin fμ₂ Q₁ x₀) x₀) Q₁ xBar)
  refine smoothed_pair_excessive_gap_of_linearized_prox_minimizers
    (xμ₁uBar := xμ₁uBar) hconv hfμ₂_grad ?_ hbar_min' ?_ ?_ hμ₁
  · intro x hx
    apply (hsmooth x hx).trans
    exact add_le_add le_rfl (by linarith only [mul_le_mul_of_nonneg_left (hprox x hx) hL])
  · intro x hx
    exact le_trans (by positivity) (hprox x hx)
  · rw [hφμ₁]
    exact add_le_add (hsupport _ xμ₁uBar.property) le_rfl

end
