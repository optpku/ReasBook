/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_26
import ReasLib.Analysis.Convex.Secant

universe u v

/- Lemma 3.37 is a bridge/view item in the chapter's one-variable convex value-function domain.

The preceding `Chap02/Proposition_2_26` exposes:
- `ConvexOn.secant_lower_bound_left_shift`, the one-variable secant estimate for convex scalar
  slices;
- `ConvexOn.strict_lt_and_secant_lower_bound_of_nonpos_right`, which turns convexity and sign data
  at a right endpoint into the secant lower bound;
- `secant_lower_bound_left_shift_of_finite_values`, the chapter's
  finite-value bridge for extended-real convex slices.

Specialization:
- the fixed scalar slice `estimatedValue k X : ℝ → ℝ` under the shared owner theorem
  `ConvexOn.strict_lt_and_secant_lower_bound_of_nonpos_right`.

Primitive data:
- the scalar function `estimatedValue k X`;
- a real right endpoint `τ`;
- the order comparison `t0 < t1 ≤ τ`;
- the sign data `0 < estimatedValue k X t1` and `estimatedValue k X τ ≤ 0`.

Derived API:
- the strict inequality and displayed secant lower bound from the shared owner theorem.

Source/core/bridge triage:
- source-facing: the chapter statement for the fixed scalar slice `estimatedValue k X` at a chosen
  real right endpoint `τ`;
- core/canonical: `ConvexOn.strict_lt_and_secant_lower_bound_of_nonpos_right`;
- bridge/view: the specialization of that owner theorem to the chapter notation on
  `Set.Iic τ`.
-/

/- A nonpositive terminal value at the chosen right endpoint still yields the same
strict-right-endpoint conclusion and secant lower bound. -/
-- Proof sketch: apply
-- `ConvexOn.strict_lt_and_secant_lower_bound_of_nonpos_right` directly to the convex slice on
-- `Set.Iic τ`.
#check (@_root_.estimatedValue_strict_lt_right_and_secant_lower_bound_of_nonpos_right.{u, v} :
  ∀ {Index : Type u} {Param : Type v}
    (estimatedValue : Index → Param → ℝ → ℝ) (k : Index) (X : Param)
    {t0 t1 τ : ℝ}
    (ht01 : t0 < t1)
    (ht1_le_right : t1 ≤ τ)
    (hpositive : 0 < estimatedValue k X t1)
    (hright_nonpos : estimatedValue k X τ ≤ 0)
    (hconvex : ConvexOn ℝ (Set.Iic τ) (estimatedValue k X)),
    t1 < τ ∧
      estimatedValue k X t0 ≥
        estimatedValue k X t1 + ((t1 - t0) / (τ - t1)) * estimatedValue k X t1)

/-
IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_37.lean

Lemma 3.37: if `t₀ < t₁ ≤ τ`, the scalar model value `\hat f_k^*(X; t₁)` is positive,
`\hat f_k^*(X; τ) = 0`, and `t ↦ \hat f_k^*(X; t)` is convex on `(-∞, τ]`, then `τ > t₁` and
the displayed secant lower bound holds. This specializes the nonpositive-right-endpoint
secant estimate using `estimatedValue k X τ = 0`.
-/
#check (@_root_.ConvexOn.strict_lt_and_secant_lower_bound_of_eq_zero_on_Iic.{u, v} :
  ∀ {Index : Type u} {Param : Type v}
    (estimatedValue : Index → Param → ℝ → ℝ) (k : Index) (X : Param)
    {t0 t1 τ : ℝ}
    (ht01 : t0 < t1)
    (ht1_le_right : t1 ≤ τ)
    (hpositive : 0 < estimatedValue k X t1)
    (hright_zero : estimatedValue k X τ = 0)
    (hconvex : ConvexOn ℝ (Set.Iic τ) (estimatedValue k X)),
    τ > t1 ∧
      estimatedValue k X t0 ≥
        estimatedValue k X t1 + ((t1 - t0) / (τ - t1)) * estimatedValue k X t1)
