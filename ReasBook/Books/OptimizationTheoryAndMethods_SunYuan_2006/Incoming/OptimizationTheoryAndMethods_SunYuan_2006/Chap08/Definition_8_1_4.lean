/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_3
import ReasLib.Topology.MetricSpace.LocalMinOn

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap08/Definition_8_1_4.lean
Chapter08 Definition 8.1.4: `xStar` is an isolated local minimizer of `f` on `X` when
`xStar` is a constrained local minimizer of `f` on `X`, and there exists `δ > 0` such that
every local minimizer of `f` on `X` lying in `X ∩ Metric.ball xStar δ` is equal to `xStar`. -/
#check (@_root_.IsIsolatedLocalMinOn :
    ∀ {X : Type u} [PseudoMetricSpace X] {α : Type v} [Preorder α],
      (X → α) → Set X → X → Prop)

#check (@_root_.isIsolatedLocalMinOn_iff :
    ∀ {X : Type u} [PseudoMetricSpace X] {α : Type v} [Preorder α]
      (f : X → α) (s : Set X) (xStar : X),
      IsIsolatedLocalMinOn f s xStar ↔
        IsConstrainedLocalMinOn f s xStar ∧
          ∃ δ > 0, ∀ x : X, x ∈ s ∩ Metric.ball xStar δ → IsLocalMinOn f s x → x = xStar)

#check (@_root_.IsIsolatedLocalMinOn.mem :
    ∀ {X : Type u} [PseudoMetricSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {xStar : X}, IsIsolatedLocalMinOn f s xStar → xStar ∈ s)

#check (@_root_.IsIsolatedLocalMinOn.isLocalMinOn :
    ∀ {X : Type u} [PseudoMetricSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {xStar : X}, IsIsolatedLocalMinOn f s xStar → IsLocalMinOn f s xStar)

#check (@_root_.IsIsolatedLocalMinOn.isolated :
    ∀ {X : Type u} [PseudoMetricSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {xStar : X}, IsIsolatedLocalMinOn f s xStar →
        ∃ δ > 0, ∀ x : X, x ∈ s ∩ Metric.ball xStar δ → IsLocalMinOn f s x → x = xStar)
