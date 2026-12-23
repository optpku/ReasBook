/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_2
import Mathlib.Order.Bounds.Basic

import ReasLib.Optimization.LineSearch.ArmijoBacktracking

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_5_extra_1.lean

Chapter02 Definition 2.5-extra-1. For `β ∈ (0, 1)`, `ρ ∈ (0, 1 / 2)`,
and `τ > 0`, the Armijo backtracking index `mk` is the first accepted exponent
in the geometric trials `τ, β * τ, β ^ 2 * τ, ...` along `dk`. These trials
use the normalized sequence `m ↦ β ^ m` on the scaled direction `τ • dk`.
The step size is `(β ^ mk) * τ`, and every earlier exponent fails the Armijo test.
-/
#check (_root_.IsArmijoIndex :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E → ℝ) → E → E → E → ℝ → ℝ → ℝ → ℕ → Prop)

#check (_root_.ArmijoParameters : ℝ → ℝ → ℝ → Prop)

#check (_root_.ArmijoParameters.subsingleton :
  ∀ (β ρ τ : ℝ), Subsingleton (ArmijoParameters β ρ τ))

#check (_root_.armijoParameters_iff :
  ∀ {β ρ τ : ℝ}, ArmijoParameters β ρ τ ↔
    0 < β ∧ β < 1 ∧ 0 < ρ ∧ ρ < (1 / 2 : ℝ) ∧ 0 < τ)

#check (_root_.ArmijoParameters.geometricStepSequence :
  ∀ {β ρ τ : ℝ}, ArmijoParameters β ρ τ → IsBacktrackingStepSequence (fun m ↦ β ^ m))

#check (_root_.armijoAcceptsAtExponent :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E → ℝ) → E → E → E → ℝ → ℝ → ℝ → ℕ → Prop)

#check (_root_.armijoAcceptsAtExponent_iff_armijoBacktrackingAccepts :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {m : ℕ},
    armijoAcceptsAtExponent f xk dk gk β ρ τ m ↔
      armijoBacktrackingAccepts f ρ xk gk (τ • dk) (β ^ m))

#check (_root_.armijoAcceptsAtExponent_iff :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {m : ℕ},
    armijoAcceptsAtExponent f xk dk gk β ρ τ m ↔
      f xk - f (xk + ((β ^ m) * τ) • dk) ≥
        -(ρ * (β ^ m) * τ * inner ℝ gk dk))

#check (_root_.IsArmijoIndex.subsingleton :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (xk dk gk : E) (β ρ τ : ℝ) (mk : ℕ),
    Subsingleton (IsArmijoIndex f xk dk gk β ρ τ mk))

#check (_root_.isArmijoIndex_iff :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ},
    IsArmijoIndex f xk dk gk β ρ τ mk ↔
      ArmijoParameters β ρ τ ∧
        IsBacktrackingLineSearchStep
          (fun α _ ↦ armijoBacktrackingAccepts f ρ xk gk (τ • dk) α)
          xk (τ • dk) (fun m ↦ β ^ m) mk)

#check (_root_.IsArmijoIndex.accepts :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ},
    IsArmijoIndex f xk dk gk β ρ τ mk → armijoAcceptsAtExponent f xk dk gk β ρ τ mk)

#check (_root_.IsArmijoIndex.not_accepts_of_lt :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk m : ℕ},
    IsArmijoIndex f xk dk gk β ρ τ mk → m < mk → ¬ armijoAcceptsAtExponent f xk dk gk β ρ τ m)

#check (_root_.IsArmijoIndex.le_of_accepts :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk m : ℕ},
    IsArmijoIndex f xk dk gk β ρ τ mk → armijoAcceptsAtExponent f xk dk gk β ρ τ m → mk ≤ m)

#check (_root_.IsArmijoIndex.isLeastAcceptedExponent :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ},
    IsArmijoIndex f xk dk gk β ρ τ mk →
      IsLeast {m : ℕ | armijoAcceptsAtExponent f xk dk gk β ρ τ m} mk)

#check (_root_.isArmijoIndex_iff_isLeastAcceptedExponent :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {xk dk gk : E} {β ρ τ : ℝ} {mk : ℕ},
    IsArmijoIndex f xk dk gk β ρ τ mk ↔
      ArmijoParameters β ρ τ ∧
        IsLeast {m : ℕ | armijoAcceptsAtExponent f xk dk gk β ρ τ m} mk)
