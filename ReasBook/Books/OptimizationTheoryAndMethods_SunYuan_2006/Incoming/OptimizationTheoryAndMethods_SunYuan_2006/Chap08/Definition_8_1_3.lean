/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ReasLib.Topology.MetricSpace.LocalMinOn

open scoped Topology

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap08/Definition_8_1_3.lean
Chapter 08 Definition 8.1.3. Part (1) adds feasibility to local minimality on a set.
Part (2) requires strict comparison at every distinct nearby feasible point. The closed-ball
characterizations express both conditions in pseudometric spaces. -/
#check (@_root_.IsConstrainedLocalMinOn :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α],
      (X → α) → Set X → X → Prop)

#check (@_root_.isConstrainedLocalMinOn_iff :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α]
      (f : X → α) (s : Set X) (a : X), IsConstrainedLocalMinOn f s a ↔
      a ∈ s ∧ IsLocalMinOn f s a)

#check (@_root_.IsConstrainedLocalMinOn.mem :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {a : X},
      IsConstrainedLocalMinOn f s a → a ∈ s)

#check (@_root_.IsConstrainedLocalMinOn.isLocalMinOn :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {a : X},
      IsConstrainedLocalMinOn f s a → IsLocalMinOn f s a)

#check (@_root_.IsStrictLocalMinOn :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α],
      (X → α) → Set X → X → Prop)

#check (@_root_.isStrictLocalMinOn_iff :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α]
      (f : X → α) (s : Set X) (a : X), IsStrictLocalMinOn f s a ↔
      a ∈ s ∧ ∀ᶠ x in 𝓝[s \ {a}] a, f a < f x)

#check (@_root_.IsStrictLocalMinOn.mem :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {a : X},
      IsStrictLocalMinOn f s a → a ∈ s)

#check (@_root_.IsStrictLocalMinOn.eventually_lt :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {a : X},
      IsStrictLocalMinOn f s a → ∀ᶠ x in 𝓝[s \ {a}] a, f a < f x)

#check (@_root_.IsStrictLocalMinOn.isLocalMinOn :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {a : X},
      IsStrictLocalMinOn f s a → IsLocalMinOn f s a)

#check (@_root_.IsStrictLocalMinOn.isConstrainedLocalMinOn :
    ∀ {X : Type u} [TopologicalSpace X] {α : Type v} [Preorder α]
      {f : X → α} {s : Set X} {a : X},
      IsStrictLocalMinOn f s a → IsConstrainedLocalMinOn f s a)

#check (@_root_.isConstrainedLocalMinOn_iff_exists_forall_mem_closedBall :
    ∀ {X : Type u} [PseudoMetricSpace X] {α : Type v} [Preorder α]
      (f : X → α) (s : Set X) (a : X), IsConstrainedLocalMinOn f s a ↔
      a ∈ s ∧
        ∃ δ > 0, ∀ x : X, x ∈ s ∩ Metric.closedBall a δ → f a ≤ f x)

#check (@_root_.isStrictLocalMinOn_iff_exists_forall_mem_closedBall :
    ∀ {X : Type u} [PseudoMetricSpace X] {α : Type v} [Preorder α]
      (f : X → α) (s : Set X) (a : X), IsStrictLocalMinOn f s a ↔
      a ∈ s ∧
        ∃ δ > 0,
          ∀ x : X, x ∈ s ∩ Metric.closedBall a δ → x ≠ a → f a < f x)

/- IsLocalMinOn expresses local minimality on a set. Part (1) also requires feasibility. -/
#check _root_.IsLocalMinOn
