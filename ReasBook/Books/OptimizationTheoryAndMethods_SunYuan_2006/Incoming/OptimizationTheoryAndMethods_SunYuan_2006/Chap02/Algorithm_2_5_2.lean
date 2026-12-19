/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_4
import Mathlib.Analysis.InnerProductSpace.Basic
import ReasLib.Optimization.LineSearch.ArmijoBacktracking

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Algorithm_2_5_2.lean
A successful Armijo backtracking step uses `ρ ∈ (0, 1 / 2)` and `0 < l < u < 1`.
It starts at the full step `1` and multiplies by recorded shrink factors in `[l, u]`,
using `l` after the recorded trace ends. The trial at the trace length passes the
Armijo test, and every earlier trial fails it. The finite trace determines a
least-index backtracking step for the line-search objective along the ray.
-/
#check (_root_.IsBacktrackingArmijoLineSearchStep :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E → ℝ) → E → E → E → ℝ → ℝ → ℝ → List ℝ → Prop)

#check (_root_.backtrackingArmijoStepSizes : ℝ → List ℝ → ℕ → ℝ)

#check (_root_.backtrackingArmijoStepSizes_pos :
  ∀ {l u : ℝ}, 0 < l → ∀ {ωs : List ℝ},
    (∀ ω ∈ ωs, ω ∈ Set.Icc l u) → ∀ n : ℕ,
    0 < backtrackingArmijoStepSizes l ωs n)

#check (_root_.backtrackingArmijoStepSizes_strictReduction :
  ∀ {l u : ℝ}, 0 < l → l < u → u < 1 → ∀ {ωs : List ℝ},
    (∀ ω ∈ ωs, ω ∈ Set.Icc l u) → ∀ n : ℕ,
    backtrackingArmijoStepSizes l ωs (n + 1) < backtrackingArmijoStepSizes l ωs n)

#check (_root_.isBacktrackingStepSequence_backtrackingArmijoStepSizes :
  ∀ {l u : ℝ}, 0 < l → l < u → u < 1 → ∀ {ωs : List ℝ},
    (∀ ω ∈ ωs, ω ∈ Set.Icc l u) →
    IsBacktrackingStepSequence (backtrackingArmijoStepSizes l ωs))

#check (_root_.armijoBacktrackingAccepts :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E → ℝ) → ℝ → E → E → E → ℝ → Prop)

#check (_root_.armijoBacktrackingAccepts_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ (f : E → ℝ) (ρ : ℝ) (x g d : E) (α : ℝ),
      armijoBacktrackingAccepts f ρ x g d α ↔
        f (x + α • d) ≤ f x + ρ * α * inner ℝ g d)

#check (_root_.IsBacktrackingArmijoLineSearchStep.subsingleton :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ (f : E → ℝ) (xk gk dk : E) (ρ l u : ℝ) (ωs : List ℝ),
      Subsingleton (IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs))

#check (_root_.isBacktrackingArmijoLineSearchStep_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ},
      IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs ↔
        ρ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) ∧
          0 < l ∧
          l < u ∧
          u < 1 ∧
          (∀ ω ∈ ωs, ω ∈ Set.Icc l u) ∧
          armijoBacktrackingAccepts f ρ xk gk dk
            (backtrackingArmijoStepSizes l ωs ωs.length) ∧
          ∀ n < ωs.length,
            ¬ armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs n))

#check (_root_.IsBacktrackingArmijoLineSearchStep.toIsBacktrackingStepSequence :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ},
      IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs →
      IsBacktrackingStepSequence (backtrackingArmijoStepSizes l ωs))

#check (_root_.IsBacktrackingArmijoLineSearchStep.toIsBacktrackingLineSearchStep :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ},
      IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs →
      IsBacktrackingLineSearchStep
        (fun α _ ↦ armijoBacktrackingAccepts f ρ xk gk dk α)
        xk
        dk
        (backtrackingArmijoStepSizes l ωs)
        ωs.length)

#check (_root_.IsBacktrackingArmijoLineSearchStep.acceptedStep_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ},
      IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs →
      0 < backtrackingArmijoStepSizes l ωs ωs.length)

#check (_root_.IsBacktrackingArmijoLineSearchStep.accepts :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ},
      IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs →
      armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs ωs.length))

#check (_root_.IsBacktrackingArmijoLineSearchStep.not_accepts_of_lt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ} {n : ℕ},
      IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs → n < ωs.length →
      ¬ armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs n))

#check (_root_.IsBacktrackingArmijoLineSearchStep.isLeastAcceptedIndex :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ {f : E → ℝ} {xk gk dk : E} {ρ l u : ℝ} {ωs : List ℝ},
      IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs →
      IsLeast
        {m : ℕ | armijoBacktrackingAccepts f ρ xk gk dk (backtrackingArmijoStepSizes l ωs m)}
        ωs.length)

#check (_root_.IsBacktrackingArmijoLineSearchStep.acceptedTrialPoint_eq :
  ∀ {E : Type} [Add E] [SMul ℝ E],
    ∀ (xk dk : E) (l : ℝ) (ωs : List ℝ),
      backtrackingTrialPoint xk dk (backtrackingArmijoStepSizes l ωs) ωs.length =
        xk + backtrackingArmijoStepSizes l ωs ωs.length • dk)
