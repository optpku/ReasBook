/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Span.Basic

public section

/-!
# Exercise 13.2.2: products of submodules

For a ring `R`, `R`-modules `M₁` and `M₂`, and submodules `N₁ ≤ M₁` and `N₂ ≤ M₂`, the
Cartesian product `N₁ × N₂` is a submodule of `M₁ × M₂`. The canonical owner is
`Submodule.prod N₁ N₂ : Submodule R (M₁ × M₂)`, whose carrier is the set product
`N₁ ×ˢ N₂` by `Submodule.prod_coe`.
-/

universe u v w

open Submodule

variable {R : Type u} [Semiring R] {M₁ : Type v} {M₂ : Type w}
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  (N₁ : Submodule R M₁) (N₂ : Submodule R M₂)

/-
Exercise 13.2.2

For a semiring `R`, `R`-modules `M₁` and `M₂`, and submodules `N₁ ≤ M₁` and `N₂ ≤ M₂`, the
Cartesian product `N₁ × N₂` is a submodule of `M₁ × M₂`, and its carrier is the set product
`N₁ ×ˢ N₂`.
-/
#check (Submodule.prod N₁ N₂ : Submodule R (M₁ × M₂))
#check (Submodule.prod_coe N₁ N₂ :
  (Submodule.prod N₁ N₂ : Set (M₁ × M₂)) = (N₁ : Set M₁) ×ˢ (N₂ : Set M₂))
