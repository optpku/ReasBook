/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_6_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Algorithm_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Algorithm_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_19
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Lemma_2_10

import ReasLib.Optimization.Algorithms.AcceleratedGradient.CorrectionRate

open scoped Gradient MinGradientNormAlongIterates SmoothConvex

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

local notation "p" => normSeminorm ℝ E
local notation "State" => E × E × ℝ

/- Theorem 2.26 in the input data is Theorem 2.2.6 in the printed second
edition. Both use the recursion (2.2.32). The book takes the minimum at
the selected points ŷ, while the input takes it at the outputs x. The
proof below treats both with a common upper bound. -/

private def monotoneConstantStepSchemeIAAlphaState
    (L : NNReal) (state : State) : ℝ :=
  constantStepSchemeIAlphaNext (L : ℝ) 0 state.2.2

private def monotoneConstantStepSchemeIAGammaNextState
    (L : NNReal) (state : State) : ℝ :=
  (L : ℝ) * monotoneConstantStepSchemeIAAlphaState L state ^ (2 : ℕ)

private def monotoneConstantStepSchemeIAYState
    (L : NNReal) (state : State) : E :=
  let xk := state.1
  let vk := state.2.1
  let gammak := state.2.2
  let alphak := monotoneConstantStepSchemeIAAlphaState L state
  let gammaNext := monotoneConstantStepSchemeIAGammaNextState L state
  (1 / gammak) • ((alphak * gammak) • vk + gammaNext • xk)

private def monotoneConstantStepSchemeIAXHatState
    (f : E → ℝ) (L : NNReal) (state : State) : E :=
  let yk := monotoneConstantStepSchemeIAYState L state
  yk - (1 / (L : ℝ)) • ∇ f yk

private def monotoneConstantStepSchemeIAYHatState
    (f : E → ℝ) (L : NNReal) (state : State) : E :=
  let xk := state.1
  let xHatNext := monotoneConstantStepSchemeIAXHatState f L state
  if f xk ≤ f xHatNext then xk else xHatNext

private def monotoneConstantStepSchemeIAXNextState
    (f : E → ℝ) (L : NNReal) (state : State) : E :=
  let yHatk := monotoneConstantStepSchemeIAYHatState f L state
  yHatk - (1 / (L : ℝ)) • ∇ f yHatk

private def monotoneConstantStepSchemeIAVNextState
    (f : E → ℝ) (L : NNReal) (state : State) : E :=
  let vk := state.2.1
  let gammak := state.2.2
  let alphak := monotoneConstantStepSchemeIAAlphaState L state
  let gammaNext := monotoneConstantStepSchemeIAGammaNextState L state
  let yk := monotoneConstantStepSchemeIAYState L state
  (1 / gammaNext) • (((1 - alphak) * gammak) • vk - alphak • ∇ f yk)

/-- Method `(2.2.32)`: the recursive monotone type-I trajectory with state `(xₖ, vₖ, γₖ)`,
started from `(x₀, x₀, 3L)`. The source-named points `yₖ`, `x̂ₖ₊₁`, and `ŷₖ` are derived from the
current state, and the next iterate is the reciprocal-`L` gradient step from `ŷₖ`. -/
noncomputable def monotoneConstantStepSchemeIA
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    ℕ → E × E × ℝ
  | 0 => (x0, x0, 3 * (L : ℝ))
  | k + 1 =>
      let state := monotoneConstantStepSchemeIA f L x0 k
      let xNext := monotoneConstantStepSchemeIAXNextState f L state
      let vNext := monotoneConstantStepSchemeIAVNextState f L state
      let gammaNext := monotoneConstantStepSchemeIAGammaNextState L state
      (xNext, vNext, gammaNext)

/-- The main iterate sequence `xₖ` of the monotone type-I trajectory. -/
noncomputable def monotoneConstantStepSchemeIAX
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    ℕ → E :=
  fun k ↦ (monotoneConstantStepSchemeIA f L x0 k).1

/-- The estimating-sequence centers `vₖ` of the monotone type-I trajectory. -/
noncomputable def monotoneConstantStepSchemeIAV
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    ℕ → E :=
  fun k ↦ (monotoneConstantStepSchemeIA f L x0 k).2.1

/-- The curvature sequence `γₖ` of the monotone type-I trajectory. -/
noncomputable def monotoneConstantStepSchemeIAGamma
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    ℕ → ℝ :=
  fun k ↦ (monotoneConstantStepSchemeIA f L x0 k).2.2

/-- The coefficient sequence `αₖ` of the monotone type-I trajectory. -/
noncomputable def monotoneConstantStepSchemeIAAlpha
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    ℕ → ℝ :=
  fun k ↦ monotoneConstantStepSchemeIAAlphaState L (monotoneConstantStepSchemeIA f L x0 k)

/-- The interpolation sequence `yₖ` of the monotone type-I trajectory. -/
noncomputable def monotoneConstantStepSchemeIAY
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    ℕ → E :=
  fun k ↦ monotoneConstantStepSchemeIAYState L (monotoneConstantStepSchemeIA f L x0 k)

/-- The trial gradient-step points `x̂ₖ`. We set `x̂₀ = x₀`, while the source recursion uses the
successor values `x̂ₖ₊₁`. -/
noncomputable def monotoneConstantStepSchemeIAXHat
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    ℕ → E
  | 0 => x0
  | k + 1 => monotoneConstantStepSchemeIAXHatState f L (monotoneConstantStepSchemeIA f L x0 k)

/-- The selected comparison points `ŷₖ` of the monotone type-I trajectory. -/
noncomputable def monotoneConstantStepSchemeIAYHat
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    ℕ → E :=
  fun k ↦ monotoneConstantStepSchemeIAYHatState f L (monotoneConstantStepSchemeIA f L x0 k)

@[simp] theorem monotoneConstantStepSchemeIA_zero
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    monotoneConstantStepSchemeIA f L x0 0 = (x0, x0, 3 * (L : ℝ)) :=
  rfl

@[simp] theorem monotoneConstantStepSchemeIA_succ
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    monotoneConstantStepSchemeIA f L x0 (k + 1) =
      let state := monotoneConstantStepSchemeIA f L x0 k
      let xNext := monotoneConstantStepSchemeIAXNextState f L state
      let vNext := monotoneConstantStepSchemeIAVNextState f L state
      let gammaNext := monotoneConstantStepSchemeIAGammaNextState L state
      (xNext, vNext, gammaNext) :=
  rfl

@[simp] theorem monotoneConstantStepSchemeIAX_zero
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    monotoneConstantStepSchemeIAX f L x0 0 = x0 :=
  rfl

@[simp] theorem monotoneConstantStepSchemeIAV_zero
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    monotoneConstantStepSchemeIAV f L x0 0 = x0 :=
  rfl

@[simp] theorem monotoneConstantStepSchemeIAGamma_zero
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    monotoneConstantStepSchemeIAGamma f L x0 0 = 3 * (L : ℝ) :=
  rfl

@[simp] private theorem monotoneConstantStepSchemeIAAlpha_eq
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    monotoneConstantStepSchemeIAAlpha f L x0 k =
      constantStepSchemeIAlphaNext
        (L : ℝ) 0 (monotoneConstantStepSchemeIAGamma f L x0 k) :=
  rfl

@[simp] private theorem monotoneConstantStepSchemeIAGamma_succ_eq_L_mul_sq
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    monotoneConstantStepSchemeIAGamma f L x0 (k + 1) =
      (L : ℝ) * monotoneConstantStepSchemeIAAlpha f L x0 k ^ (2 : ℕ) :=
  rfl

/-- The interpolation points satisfy the owner optimal-method formula specialized to `μ = 0`. -/
private theorem monotoneConstantStepSchemeIAY_eq
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    monotoneConstantStepSchemeIAY f L x0 k =
      (1 / monotoneConstantStepSchemeIAGamma f L x0 k) •
        ((monotoneConstantStepSchemeIAAlpha f L x0 k *
              monotoneConstantStepSchemeIAGamma f L x0 k) •
            monotoneConstantStepSchemeIAV f L x0 k +
          monotoneConstantStepSchemeIAGamma f L x0 (k + 1) •
            monotoneConstantStepSchemeIAX f L x0 k) := by
  rfl

@[simp] theorem monotoneConstantStepSchemeIAXHat_zero
    (f : E → ℝ) (L : NNReal) (x0 : E) :
    monotoneConstantStepSchemeIAXHat f L x0 0 = x0 :=
  rfl

/-- The trial points `x̂ₖ₊₁` are the reciprocal-`L` gradient steps from `yₖ`. -/
@[simp] theorem monotoneConstantStepSchemeIAXHat_succ
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    monotoneConstantStepSchemeIAXHat f L x0 (k + 1) =
      monotoneConstantStepSchemeIAY f L x0 k -
        (1 / (L : ℝ)) • ∇ f (monotoneConstantStepSchemeIAY f L x0 k) := by
  rfl

/-- Each comparison point `ŷₖ` is chosen between the current iterate `xₖ` and the trial point
`x̂ₖ₊₁`. -/
@[simp] theorem monotoneConstantStepSchemeIAYHat_eq_if
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    monotoneConstantStepSchemeIAYHat f L x0 k =
      if f (monotoneConstantStepSchemeIAX f L x0 k) ≤
          f (monotoneConstantStepSchemeIAXHat f L x0 (k + 1))
      then monotoneConstantStepSchemeIAX f L x0 k
      else monotoneConstantStepSchemeIAXHat f L x0 (k + 1) := by
  rfl

/-- The selected comparison point has objective value no larger than `x̂ₖ₊₁`. -/
private theorem monotoneConstantStepSchemeIAYHat_objective_le_xHat
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    f (monotoneConstantStepSchemeIAYHat f L x0 k) ≤
      f (monotoneConstantStepSchemeIAXHat f L x0 (k + 1)) := by
  by_cases h :
      f (monotoneConstantStepSchemeIAX f L x0 k) ≤
        f (monotoneConstantStepSchemeIAXHat f L x0 (k + 1))
  · rw [monotoneConstantStepSchemeIAYHat_eq_if, if_pos h]
    exact h
  · rw [monotoneConstantStepSchemeIAYHat_eq_if, if_neg h]

/-- Helper for Theorem 2.26: the selected comparison point has objective value no larger than the
current iterate `xₖ`. -/
private theorem monotoneConstantStepSchemeIAYHat_objective_le_x
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    f (monotoneConstantStepSchemeIAYHat f L x0 k) ≤
      f (monotoneConstantStepSchemeIAX f L x0 k) := by
  -- The `if` defining `ŷₖ` chooses the lower-objective point between `xₖ` and `x̂ₖ₊₁`.
  by_cases h :
      f (monotoneConstantStepSchemeIAX f L x0 k) ≤
        f (monotoneConstantStepSchemeIAXHat f L x0 (k + 1))
  · rw [monotoneConstantStepSchemeIAYHat_eq_if, if_pos h]
  · rw [monotoneConstantStepSchemeIAYHat_eq_if, if_neg h]
    exact le_of_not_ge h

/-- The actual iterates are the reciprocal-`L` gradient steps from the selected comparison
points `ŷₖ`. -/
@[simp] theorem monotoneConstantStepSchemeIAX_succ
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    monotoneConstantStepSchemeIAX f L x0 (k + 1) =
      monotoneConstantStepSchemeIAYHat f L x0 k -
        (1 / (L : ℝ)) • ∇ f (monotoneConstantStepSchemeIAYHat f L x0 k) := by
  rfl

/-- The center update matches the owner optimal-method recurrence specialized to `μ = 0`. -/
private theorem monotoneConstantStepSchemeIAV_succ
    (f : E → ℝ) (L : NNReal) (x0 : E) (k : ℕ) :
    monotoneConstantStepSchemeIAV f L x0 (k + 1) =
      (1 / monotoneConstantStepSchemeIAGamma f L x0 (k + 1)) •
        (((1 - monotoneConstantStepSchemeIAAlpha f L x0 k) *
              monotoneConstantStepSchemeIAGamma f L x0 k) •
            monotoneConstantStepSchemeIAV f L x0 k -
          monotoneConstantStepSchemeIAAlpha f L x0 k •
            ∇ f (monotoneConstantStepSchemeIAY f L x0 k)) := by
  rfl

/-- The curvature sequence stays positive once `L > 0`. -/
private theorem monotoneConstantStepSchemeIAGamma_pos
    (f : E → ℝ) (L : NNReal) (x0 : E) (hL : 0 < (L : ℝ)) :
    ∀ k : ℕ, 0 < monotoneConstantStepSchemeIAGamma f L x0 k
  | 0 => by
      simpa using show 0 < 3 * (L : ℝ) from by nlinarith
  | k + 1 => by
      have hk : 0 < monotoneConstantStepSchemeIAGamma f L x0 k :=
        monotoneConstantStepSchemeIAGamma_pos f L x0 hL k
      have hα :
          0 <
            constantStepSchemeIAlphaNext
              (L : ℝ) 0 (monotoneConstantStepSchemeIAGamma f L x0 k) :=
        constantStepSchemeIAlphaNext_pos hL hk
      have hsucc :
          0 <
            (L : ℝ) * monotoneConstantStepSchemeIAAlpha f L x0 k ^ (2 : ℕ) := by
        positivity
      simpa [monotoneConstantStepSchemeIAGamma_succ_eq_L_mul_sq] using hsucc

private theorem monotoneConstantStepSchemeIAAlpha_mem_Ioo
    (f : E → ℝ) (L : NNReal) (x0 : E) (hL : 0 < (L : ℝ)) (k : ℕ) :
    monotoneConstantStepSchemeIAAlpha f L x0 k ∈ Set.Ioo (0 : ℝ) 1 := by
  simpa [monotoneConstantStepSchemeIAAlpha_eq] using
    constantStepSchemeIAlphaNext_mem_Ioo hL hL
      (monotoneConstantStepSchemeIAGamma_pos f L x0 hL k)

private theorem monotoneConstantStepSchemeIAAlpha_equation
    (f : E → ℝ) (L : NNReal) (x0 : E) (hL : 0 < (L : ℝ)) (k : ℕ) :
    (L : ℝ) * monotoneConstantStepSchemeIAAlpha f L x0 k ^ (2 : ℕ) =
      (1 - monotoneConstantStepSchemeIAAlpha f L x0 k) *
          monotoneConstantStepSchemeIAGamma f L x0 k +
        monotoneConstantStepSchemeIAAlpha f L x0 k * 0 := by
  have hEq :
      (L : ℝ) * constantStepSchemeIAlphaNext (L : ℝ) 0
          (monotoneConstantStepSchemeIAGamma f L x0 k) ^ (2 : ℕ) =
        (1 - constantStepSchemeIAlphaNext (L : ℝ) 0
            (monotoneConstantStepSchemeIAGamma f L x0 k)) *
            monotoneConstantStepSchemeIAGamma f L x0 k +
          constantStepSchemeIAlphaNext (L : ℝ) 0
            (monotoneConstantStepSchemeIAGamma f L x0 k) * 0 := by
    exact constantStepSchemeIAlphaNext_satisfies_equation hL
      (monotoneConstantStepSchemeIAGamma_pos f L x0 hL k)
  simpa [monotoneConstantStepSchemeIAAlpha_eq] using hEq

/-- The recursive monotone type-I trajectory, viewed through the owner optimal-method recurrence
API. -/
def monotoneConstantStepSchemeIAToOptimalMethodRecurrence
    (f : E → ℝ) (L : NNReal) (x0 : E) (hL : 0 < (L : ℝ)) :
    OptimalMethodRecurrence f (L : ℝ) 0 x0 (3 * (L : ℝ)) where
  L_pos := hL
  mu_nonneg := by positivity
  gamma0_pos := by
    linarith
  x := monotoneConstantStepSchemeIAX f L x0
  y := monotoneConstantStepSchemeIAY f L x0
  v := monotoneConstantStepSchemeIAV f L x0
  alpha := monotoneConstantStepSchemeIAAlpha f L x0
  gamma := monotoneConstantStepSchemeIAGamma f L x0
  x_zero := monotoneConstantStepSchemeIAX_zero f L x0
  v_zero := monotoneConstantStepSchemeIAV_zero f L x0
  gamma_zero := monotoneConstantStepSchemeIAGamma_zero f L x0
  alpha_mem_Ioo := monotoneConstantStepSchemeIAAlpha_mem_Ioo f L x0 hL
  alpha_equation := monotoneConstantStepSchemeIAAlpha_equation f L x0 hL
  gamma_succ := by
    intro k
    calc
      monotoneConstantStepSchemeIAGamma f L x0 (k + 1) =
          (L : ℝ) * monotoneConstantStepSchemeIAAlpha f L x0 k ^ (2 : ℕ) := by
            exact monotoneConstantStepSchemeIAGamma_succ_eq_L_mul_sq f L x0 k
      _ =
          (1 - monotoneConstantStepSchemeIAAlpha f L x0 k) *
              monotoneConstantStepSchemeIAGamma f L x0 k +
            monotoneConstantStepSchemeIAAlpha f L x0 k * 0 := by
              exact monotoneConstantStepSchemeIAAlpha_equation f L x0 hL k
  y_eq := by
    intro k
    simpa using monotoneConstantStepSchemeIAY_eq f L x0 k
  v_succ := by
    intro k
    simpa using monotoneConstantStepSchemeIAV_succ f L x0 k

/-- Under the intrinsic reciprocal-`L` gradient-step hypotheses, the monotone type-I trajectory
inherits the descent inequality of the general optimal-method scheme. -/
def monotoneConstantStepSchemeIAToGeneralOptimalMethodScheme
    (f : E → ℝ) (L : NNReal) (x0 : E)
    (hL : 0 < (L : ℝ))
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f)) :
    GeneralOptimalMethodScheme f (L : ℝ) 0 x0 (3 * (L : ℝ)) where
  toOptimalMethodRecurrence :=
    monotoneConstantStepSchemeIAToOptimalMethodRecurrence f L x0 hL
  x_succ_le := by
    intro k
    have hx_le_yHat :
        f (monotoneConstantStepSchemeIAX f L x0 (k + 1)) ≤
          f (monotoneConstantStepSchemeIAYHat f L x0 k) := by
      have hx_desc :
          f (monotoneConstantStepSchemeIAX f L x0 (k + 1)) ≤
            f (monotoneConstantStepSchemeIAYHat f L x0 k) -
              (1 / (2 * (L : ℝ))) *
                ‖∇ f (monotoneConstantStepSchemeIAYHat f L x0 k)‖ ^ (2 : ℕ) := by
        simpa [monotoneConstantStepSchemeIAX_succ] using
          gradient_step_value_descent_of_lipschitzGradient
            f hL (fun x ↦ (hgrad x).differentiableAt)
            (by simpa using! hgrad_lipschitz)
            (monotoneConstantStepSchemeIAYHat f L x0 k)
      calc
        f (monotoneConstantStepSchemeIAX f L x0 (k + 1)) ≤
            f (monotoneConstantStepSchemeIAYHat f L x0 k) -
              (1 / (2 * (L : ℝ))) *
                ‖∇ f (monotoneConstantStepSchemeIAYHat f L x0 k)‖ ^ (2 : ℕ) := hx_desc
        _ ≤ f (monotoneConstantStepSchemeIAYHat f L x0 k) := by
          exact sub_le_self _ (by positivity)
    have hxHat_desc :
        f (monotoneConstantStepSchemeIAXHat f L x0 (k + 1)) ≤
          f (monotoneConstantStepSchemeIAY f L x0 k) -
            (1 / (2 * (L : ℝ))) *
              ‖∇ f (monotoneConstantStepSchemeIAY f L x0 k)‖ ^ (2 : ℕ) := by
      simpa [monotoneConstantStepSchemeIAXHat_succ] using
        gradient_step_value_descent_of_lipschitzGradient
          f hL (fun x ↦ (hgrad x).differentiableAt)
          (by simpa using! hgrad_lipschitz)
          (monotoneConstantStepSchemeIAY f L x0 k)
    calc
      f (monotoneConstantStepSchemeIAX f L x0 (k + 1)) ≤
          f (monotoneConstantStepSchemeIAYHat f L x0 k) := hx_le_yHat
      _ ≤ f (monotoneConstantStepSchemeIAXHat f L x0 (k + 1)) :=
          monotoneConstantStepSchemeIAYHat_objective_le_xHat f L x0 k
      _ ≤
          f (monotoneConstantStepSchemeIAY f L x0 k) -
            (1 / (2 * (L : ℝ))) *
              ‖∇ f (monotoneConstantStepSchemeIAY f L x0 k)‖ ^ (2 : ℕ) := hxHat_desc

/-- Helper for Theorem 2.26: when `L = 0`, the Lipschitz-gradient hypothesis forces the ambient
gradient to vanish everywhere, so the finite-window minimum gradient norm is exactly zero. -/
private lemma schemeIA_minGradientNorm_eq_zero_of_L_eq_zero
    {L : NNReal} {f : E → ℝ}
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : E)
    (hxStar : IsMinOn f Set.univ xStar)
    (samples : ℕ → E)
    {T : ℕ}
    (hL0 : (L : ℝ) = 0) :
    g[f; samples; 0, T | Nat.zero_le T] = 0 := by
  -- A global minimizer is stationary, so the `0`-Lipschitz gradient field is identically zero.
  have hgrad_zero_at_minimizer : ∇ f xStar = 0 :=
    isMinOn_gradient_eq_zero hxStar
  have hgrad_zero : ∀ x : E, ∇ f x = 0 := by
    intro x
    have hdist := hgrad_lipschitz.dist_le_mul x xStar
    have hdist0 : dist (∇ f x) (∇ f xStar) = 0 := by
      apply le_antisymm
      · simpa [hL0] using hdist
      · exact dist_nonneg
    simpa [hgrad_zero_at_minimizer] using eq_of_dist_eq_zero hdist0
  -- The window minimum is attained at some iterate, and that iterate has zero gradient norm.
  rcases minGradientNormAlongIterates.exists_eq
      f samples (Nat.zero_le T) with
    ⟨i, -, -, hi⟩
  rw [hi, hgrad_zero, norm_zero]

/-- Helper for Theorem 2.26: the finite-window minimum gradient norm is nonnegative because it is
attained by a gradient norm in the window. -/
private lemma schemeIA_minGradientNorm_nonneg
    {f : E → ℝ}
    (samples : ℕ → E)
    (T : ℕ) :
    0 ≤ g[f; samples; 0, T | Nat.zero_le T] := by
  -- The owner minimum is realized by one iterate in the window.
  rcases minGradientNormAlongIterates.exists_eq
      f samples (Nat.zero_le T) with
    ⟨i, -, -, hi⟩
  rw [hi]
  exact norm_nonneg _

/-- Helper for Theorem 2.26: the explicit cubic denominator in the displayed rate is positive for
every admissible horizon `T ≥ 1`. -/
private lemma monotoneConstantStepSchemeIA_explicit_denominator_pos
    {T : ℕ} (hT : 1 ≤ T) :
    0 <
      ((4 / 3 : ℝ) * (T + 2 : ℝ) ^ (3 : ℕ) -
        (9 / 4 : ℝ) * (T + 2 : ℝ) -
        (9 / 8 : ℝ)) := by
  -- Factor the cubic denominator as `((2x - 3) (4x + 3)^2) / 24` at `x = T + 2`.
  have hT' : (1 : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hT
  have hx : (3 : ℝ) ≤ (T : ℝ) + 2 := by
    nlinarith
  have hfactor_pos : 0 < 2 * ((T : ℝ) + 2) - 3 := by
    nlinarith
  have hsquare_pos : 0 < (4 * ((T : ℝ) + 2) + 3) ^ (2 : ℕ) := by
    positivity
  have hprod_pos :
      0 < (2 * ((T : ℝ) + 2) - 3) * (4 * ((T : ℝ) + 2) + 3) ^ (2 : ℕ) := by
    positivity
  have hrewrite :
      ((4 / 3 : ℝ) * (T + 2 : ℝ) ^ (3 : ℕ) -
          (9 / 4 : ℝ) * (T + 2 : ℝ) -
          (9 / 8 : ℝ)) =
        ((2 * ((T : ℝ) + 2) - 3) * (4 * ((T : ℝ) + 2) + 3) ^ (2 : ℕ)) / 24 := by
    ring
  rw [hrewrite]
  positivity

open ReasLib.Optimization

/-- The two choices of sampling point both satisfy the stronger cubic
estimate. The proof uses the potential of the corrected accelerated
recurrence, without extra assumptions on which branch is taken. -/
theorem monotoneConstantStepSchemeIA_cubic_bound
    {L : NNReal} {f : E → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hl : LipschitzWith L (∇ f))
    (z : E) (hz : IsMinOn f Set.univ z) (x0 : E)
    {T : ℕ} (hT : 1 ≤ T) {samples : ℕ → E}
    (hs : samples = monotoneConstantStepSchemeIAX f L x0 ∨
      samples = monotoneConstantStepSchemeIAYHat f L x0) :
    g[f; samples; 0, T | Nat.zero_le T] ^ 2 * ((T : ℝ) + 2)^3 ≤ 12 * ((L : ℝ) * ‖x0 - z‖)^2 := by
  by_cases h0 : (L : ℝ) = 0
  · rw [schemeIA_minGradientNorm_eq_zero_of_L_eq_zero hl z hz samples h0]
    simp [h0]
  have hp : 0 < (L : ℝ) := lt_of_le_of_ne L.2 (Ne.symm h0)
  let a : AcceleratedGradientRecurrence f (L : ℝ) 0 x0 (3 * (L : ℝ)) :=
    monotoneConstantStepSchemeIAToOptimalMethodRecurrence f L x0 hp
  let u := monotoneConstantStepSchemeIAYHat f L x0
  have he (k : ℕ) : monotoneConstantStepSchemeIAXHat f L x0 (k+1) = a.trial k :=
    monotoneConstantStepSchemeIAXHat_succ f L x0 k
  have hcorr : a.HasCorrection u := by
    constructor
    · intro k
      rw [← he]
      exact monotoneConstantStepSchemeIAYHat_objective_le_xHat f L x0 k
    · intro k
      exact monotoneConstantStepSchemeIAX_succ f L x0 k
  have hsel (k : ℕ) : u k = a.x k ∨ u k = a.trial k := by
    unfold u
    rw [monotoneConstantStepSchemeIAYHat_eq_if, ← he]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb (k : ℕ) (hk : k ≤ T) :
      g[f; samples; 0, T | Nat.zero_le T] ^ 2 ≤ ‖∇ f (samples k)‖^2 :=
    (sq_le_sq₀ (schemeIA_minGradientNorm_nonneg (f := f) samples T) (norm_nonneg _)).mpr
      (minGradientNormAlongIterates.le f samples (Nat.zero_le T) (Nat.zero_le k) hk)
  rcases hs with rfl | rfl
  · exact hcorr.output_bound hc hg hl hz (sq_nonneg _) hT (fun k _ hk => hb k hk)
  · exact hcorr.selection_bound hsel hc hg hl hz (sq_nonneg _) (fun k hk => hb k hk)

private theorem schemeIA_explicit_bound
    {L : NNReal} {f : E → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hl : LipschitzWith L (∇ f))
    (z : E) (hz : IsMinOn f Set.univ z) (x0 : E)
    {T : ℕ} (hT : 1 ≤ T) {samples : ℕ → E}
    (hs : samples = monotoneConstantStepSchemeIAX f L x0 ∨
      samples = monotoneConstantStepSchemeIAYHat f L x0) :
    g[f; samples; 0, T | Nat.zero_le T] ≤
      (4 * (L : ℝ) * ‖x0 - z‖) /
        Real.sqrt ((4 / 3 : ℝ) * (T + 2 : ℝ)^3 - (9 / 4 : ℝ) * (T + 2 : ℝ) - 9/8) := by
  have hd := monotoneConstantStepSchemeIA_explicit_denominator_pos hT
  let G := g[f; samples; 0, T | Nat.zero_le T]
  have hcub : G^2 * ((T : ℝ) + 2)^3 ≤ 12 * ((L : ℝ) * ‖x0 - z‖)^2 :=
    monotoneConstantStepSchemeIA_cubic_bound hc hg hl z hz x0 hT hs
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hd.le]
  change G^2 * _ ≤ _
  linarith only [hcub, sq_nonneg G,
    mul_nonneg (sq_nonneg G) (show 0 ≤ (T : ℝ) + 2 by positivity)]

/-- Theorem 2.26 in the source JSON, sampling the outputs x. -/
theorem monotoneConstantStepSchemeIA_minGradientNormAlongIterates_le_explicit_bound
    {L : NNReal} {f : E → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : E)
    (hxStar : IsMinOn f Set.univ xStar)
    (x0 : E)
    {T : ℕ} (hT : 1 ≤ T) :
    g[f; monotoneConstantStepSchemeIAX f L x0; 0, T | Nat.zero_le T] ≤
      (4 * (L : ℝ) * ‖x0 - xStar‖) /
        Real.sqrt
          ((4 / 3 : ℝ) * (T + 2 : ℝ) ^ (3 : ℕ) -
            (9 / 4 : ℝ) * (T + 2 : ℝ) -
            (9 / 8 : ℝ)) :=
  schemeIA_explicit_bound hconvex hgrad hgrad_lipschitz xStar hxStar x0 hT (Or.inl rfl)

/-- Theorem 2.2.6, (2.2.34), in the printed book, sampling the selected points ŷ. -/
theorem monotoneConstantStepSchemeIA_selected_minGradientNormAlongIterates_le_explicit_bound
    {L : NNReal} {f : E → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : E)
    (hxStar : IsMinOn f Set.univ xStar)
    (x0 : E)
    {T : ℕ} (hT : 1 ≤ T) :
    g[f; monotoneConstantStepSchemeIAYHat f L x0; 0, T | Nat.zero_le T] ≤
      (4 * (L : ℝ) * ‖x0 - xStar‖) /
        Real.sqrt
          ((4 / 3 : ℝ) * (T + 2 : ℝ) ^ (3 : ℕ) -
            (9 / 4 : ℝ) * (T + 2 : ℝ) -
            (9 / 8 : ℝ)) :=
  schemeIA_explicit_bound hconvex hgrad hgrad_lipschitz xStar hxStar x0 hT (Or.inr rfl)

/-- Finite-dimensional Chapter 2 bridge form of Theorem 2.26 using the source-facing notation
`f ∈ 𝓕[L, normSeminorm ℝ E]¹¹`. -/
theorem monotoneConstantStepSchemeIA_minGradientNormAlongIterates_le_explicit_bound_of_mem_F11
    [FiniteDimensional ℝ E]
    {L : NNReal} {f : E → ℝ}
    (hf : f ∈ 𝓕[L, p]¹¹)
    (xStar : E)
    (hxStar : IsMinOn f Set.univ xStar)
    (x0 : E)
    {T : ℕ} (hT : 1 ≤ T) :
    g[f; monotoneConstantStepSchemeIAX f L x0; 0, T | Nat.zero_le T] ≤
      (4 * (L : ℝ) * ‖x0 - xStar‖) /
        Real.sqrt
          ((4 / 3 : ℝ) * (T + 2 : ℝ) ^ (3 : ℕ) -
            (9 / 4 : ℝ) * (T + 2 : ℝ) -
            (9 / 8 : ℝ)) :=
  monotoneConstantStepSchemeIA_minGradientNormAlongIterates_le_explicit_bound
    hf.convexOn hf.hasGradientAt hf.gradient_lipschitz xStar hxStar x0 hT
