/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Basic

/-!
# Example 13.1.1: `R` as an `R`-module

Example 13.1.1: the ring `R` itself is an `R`-module in the obvious way, with addition and
scalar multiplication defined by the addition and multiplication of `R`: `x • y = x * y`.

Mathlib owns this as the canonical "regular module" instance `Semiring.toModule : Module R R`,
registered for every `[Semiring R]` (hence for the chapter's `[CommRing R]`). Consequently no
new declaration is introduced here; the labelled checks below identify the instance, the
scalar action `x • y = x * y` (`smul_eq_mul`), and the four module laws of Definition 13.1.1
(`mul_smul`, `Module.add_smul`, `smul_add`, `one_smul`).
-/

universe u

-- Example 13.1.1. `R` is an `R`-module via `Semiring.toModule`, whose scalar action is the
-- multiplication of `R`.
#check @Semiring.toModule
#check @Module
#check smul_eq_mul
#check mul_smul
#check Module.add_smul
#check smul_add
#check one_smul
example (R : Type u) [Semiring R] : Module R R :=
  Semiring.toModule

example (R : Type u) [CommRing R] : Module R R :=
  inferInstance
