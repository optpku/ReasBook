/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import ReasLib.Analysis.Convex.MaxRepresentation

open scoped Gradient

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_63.lean
Definition 6.63 describes a max-representation of `f` with a `p`-uniformly convex dual term.
The supplied dual set `Qd` is nonempty and closed, and `g` is differentiable on it and uniformly
convex with power modulus `r ↦ (1 / p) * σg * r^p`, for `p ≥ 2` and `σg > 0`. With zero
primal offset and zero prox term, the representation gives
`f x = sup_{v ∈ Qd} ((A x) v - g v)` and the selector `u x` is a feasible maximizer.
Uniform convexity gives convexity of `Qd` and strict convexity of `g`. Strict concavity of
the dual maximand gives uniqueness, so `f x = (A x) (u x) - g (u x)` and every feasible
dual value is bounded above by `f x`. In the real Hilbert setting, the within-set gradient
of `g` gives the first-order lower support with the same power remainder. -/
#check (_root_.IsMaxRepWithUniformlyConvexDual :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (_f : E → ℝ) (_A : E →L[ℝ] StrongDual ℝ E₂) (_Qd : Set E₂)
    (_g : E₂ → ℝ) (_u : E → E₂) (_p _σg : ℝ), Prop)

#check (_root_.IsMaxRepWithUniformlyConvexDual.instFactDualPayload :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    [_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg],
    Fact
      (UniformConvexOn Qd (uniformConvexPowerModulus σg p) g ∧
        ∀ x : E,
          u x ∈ smoothedPrimalObjectiveArgmax A Qd g 0 0 x ∧
            f x = smoothedPrimalObjective A Qd 0 g 0 0 x))

#check (_root_.IsMaxRepWithUniformlyConvexDual.dualSet_convex :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    (_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg),
    Convex ℝ Qd)

#check (_root_.IsMaxRepWithUniformlyConvexDual.dualTerm_strictConvexOn :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    (_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg),
    StrictConvexOn ℝ Qd g)

#check (_root_.IsMaxRepWithUniformlyConvexDual.maximand_strictConcaveOn :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    (_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg) (x : E),
    StrictConcaveOn ℝ Qd (smoothedPrimalObjectiveMaximand A g 0 0 x))

#check (_root_.IsMaxRepWithUniformlyConvexDual.argmax_eq :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    (_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg)
    (x : E) {v : E₂} (_hv : v ∈ smoothedPrimalObjectiveArgmax A Qd g 0 0 x),
    v = u x)

#check (_root_.IsMaxRepWithUniformlyConvexDual.objective_eq_argmax :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    (_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg) (x : E),
    f x = (A x) (u x) - g (u x))

#check (_root_.IsMaxRepWithUniformlyConvexDual.maximand_le_objective :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    (_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg)
    (x : E) {v : E₂} (_hv : v ∈ Qd),
    (A x) v - g v ≤ f x)

#check (_root_.IsMaxRepWithUniformlyConvexDual.argmax_unique :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    (_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg)
    (x : E) {v : E₂} (_hv : v ∈ Qd)
    (_hv_eq : (A x) v - g v = f x),
    v = u x)

#check (_root_.IsMaxRepWithUniformlyConvexDual.dualTerm_lower_tangent_power :
  ∀ {E : Type u} {E₂ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {f : E → ℝ} {A : E →L[ℝ] StrongDual ℝ E₂} {Qd : Set E₂}
    {g : E₂ → ℝ} {u : E → E₂} {p σg : ℝ}
    (_h : IsMaxRepWithUniformlyConvexDual f A Qd g u p σg)
    {u₁ u₂ : E₂} (_hu₁ : u₁ ∈ Qd) (_hu₂ : u₂ ∈ Qd),
    g u₂ ≥ g u₁ + inner ℝ (gradientWithin g Qd u₁) (u₂ - u₁) +
      uniformConvexPowerModulus σg p ‖u₂ - u₁‖)
