/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

import ReasLib.Optimization.Algorithms.AcceleratedGradient.Recurrence

open scoped BigOperators Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Algorithm_2_2.lean
Algorithm 2.2 gives a general optimal-method scheme with `L > 0`, `mu ≥ 0`, initial point `x0`,
and initial curvature `gamma0 > 0`. Its sequences `x`, `y`, `v`, `alpha`, and `gamma` obey
the initialization, coefficient and curvature update (a), interpolation (b), and center
update (d). The next iterate obeys the descent inequality (c)
`f(x_{k+1}) ≤ f(y_k) - (1 / (2 * L)) * ‖∇ f(y_k)‖^2`.
The source is written on `ℝⁿ`, and the recurrence applies in real Hilbert spaces.

The attached estimating-sequence weights obey `λ₀ = 1` and `λₖ₊₁ = (1 - αₖ) λₖ`.
The coefficients and weights are positive, and `γₖ - μ = λₖ (γ₀ - μ)`. The weighted average
of sampled points or gradients uses the coefficients `αᵢ / λᵢ₊₁` for `i < k` and normalization
`λₖ / (1 - λₖ)`. Both the recurrence and the descent scheme can be viewed as the main iterate
sequence.
Algorithm 2.3 realizes the recurrence by a constant-step scheme, and Algorithm 2.4 eliminates
the auxiliary data to obtain the type-II momentum recurrence. -/
#check (@_root_.ReasLib.Optimization.AcceleratedGradientScheme :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → ℝ → ℝ → E → ℝ → Type u)

/-- The chapter's optimal-method recurrence with its iterate-sequence view. -/
def OptimalMethodRecurrence (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) :=
  ReasLib.Optimization.AcceleratedGradientRecurrence f L mu x0 gamma0

/-- The chapter's descent scheme with its iterate-sequence and parent views. -/
def GeneralOptimalMethodScheme (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) :=
  ReasLib.Optimization.AcceleratedGradientScheme f L mu x0 gamma0

variable {f : E → ℝ} {L mu : ℝ} {x0 : E} {gamma0 : ℝ}

namespace OptimalMethodRecurrence

/-- The main iterate sequence `x_k` of the chapter recurrence. -/
def x (method : OptimalMethodRecurrence f L mu x0 gamma0) : ℕ → E :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.iterates method

/-- An optimal-method recurrence can be viewed as its main iterate sequence `x_k`. -/
instance : CoeFun (OptimalMethodRecurrence f L mu x0 gamma0) (fun _ ↦ ℕ → E) where
  coe method := method.x

theorem alpha_equation (method : OptimalMethodRecurrence f L mu x0 gamma0) (k : ℕ) :
    L * method.alpha k ^ (2 : ℕ) = (1 - method.alpha k) * method.gamma k + method.alpha k * mu :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.alpha_equation method k

def weight (method : OptimalMethodRecurrence f L mu x0 gamma0) : ℕ → ℝ :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.weight method

@[simp] theorem weight_zero (method : OptimalMethodRecurrence f L mu x0 gamma0) :
    method.weight 0 = 1 :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.weight_zero method

@[simp] theorem weight_succ (method : OptimalMethodRecurrence f L mu x0 gamma0) (k : ℕ) :
    method.weight (k + 1) = (1 - method.alpha k) * method.weight k :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.weight_succ method k

def weightedAverage {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (method : OptimalMethodRecurrence f L mu x0 gamma0) (z : ℕ → F) (k : ℕ) : F :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.weightedAverage method z k

private theorem weightedAverage_eq {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (method : OptimalMethodRecurrence f L mu x0 gamma0) (z : ℕ → F) (k : ℕ) :
    method.weightedAverage z k =
      (method.weight k / (1 - method.weight k)) •
        ∑ i ∈ Finset.range k, (method.alpha i / method.weight (i + 1)) • z i :=
  rfl

-- Preserve the unfolding equation used to rewrite the finite sum in chapter proofs.
attribute [eqns weightedAverage_eq] weightedAverage

theorem gamma_succ_eq_L_mul_sq (method : OptimalMethodRecurrence f L mu x0 gamma0) (k : ℕ) :
    method.gamma (k + 1) = L * method.alpha k ^ (2 : ℕ) :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.gamma_succ_eq_L_mul_sq method k

theorem alpha_pos (method : OptimalMethodRecurrence f L mu x0 gamma0) (k : ℕ) :
    0 < method.alpha k :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.alpha_pos method k

theorem weight_pos (method : OptimalMethodRecurrence f L mu x0 gamma0) (k : ℕ) :
    0 < method.weight k :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.weight_pos method k

theorem gamma_sub_mu_eq_weight_mul_initial_gap
    (method : OptimalMethodRecurrence f L mu x0 gamma0) (k : ℕ) :
    method.gamma k - mu = method.weight k * (gamma0 - mu) :=
  ReasLib.Optimization.AcceleratedGradientRecurrence.gamma_sub_mu_eq_weight_mul_initial_gap method k

end OptimalMethodRecurrence

/-- The underlying recurrence of the chapter's descent scheme. -/
def GeneralOptimalMethodScheme.toOptimalMethodRecurrence
    (method : GeneralOptimalMethodScheme f L mu x0 gamma0) :
    OptimalMethodRecurrence f L mu x0 gamma0 :=
  ReasLib.Optimization.AcceleratedGradientScheme.toOptimalMethodRecurrence method

/-- A general optimal-method scheme reuses the iterate-sequence view of its underlying optimal
method recurrence. -/
instance {f : E → ℝ} {L mu : ℝ} {x0 : E} {gamma0 : ℝ} :
    CoeFun (GeneralOptimalMethodScheme f L mu x0 gamma0) (fun _ ↦ ℕ → E) where
  coe method := method.toOptimalMethodRecurrence

/-- A general optimal-method scheme canonically forgets to its underlying optimal-method
recurrence. -/
instance {f : E → ℝ} {L mu : ℝ} {x0 : E} {gamma0 : ℝ} :
    Coe (GeneralOptimalMethodScheme f L mu x0 gamma0)
      (OptimalMethodRecurrence f L mu x0 gamma0) where
  coe method := method.toOptimalMethodRecurrence

end
