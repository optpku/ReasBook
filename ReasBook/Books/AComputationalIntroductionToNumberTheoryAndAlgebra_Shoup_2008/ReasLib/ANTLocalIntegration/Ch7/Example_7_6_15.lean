/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Pi

/-!
# Example 7.6.15: simultaneous polynomial evaluation at distinct points

Shoup, Example 7.54 (§7.4 Ring homomorphisms and isomorphisms). Let `F` be a field and let
`x₁, …, x_k` be distinct elements of `F`. The map
`ρ : F[X] ⟶ F^{×k}`, `g ↦ (g(x₁), …, g(x_k))`, is a ring homomorphism: it is obtained by applying
the family-assembly theorem for ring homomorphisms (Theorem 7.6.3) to the polynomial evaluation
maps `Polynomial.evalRingHom (x i)` at each point.

Translation. The product `F^{×k}` is the function type `Fin k → F` with the pointwise ring
structure, and `x₁, …, x_k` is the family `x : Fin k → F`. The map is the canonical mathlib
assembly `RingHom.pi (fun i ↦ Polynomial.evalRingHom (x i))`, obtained by Theorem 7.6.3 from the
single-point evaluation maps, whose underlying function is `g ↦ fun i ↦ Polynomial.eval (x i) g`.
Distinctness of the points is part of the source setup but is not needed to define `ρ`; the
kernel, surjectivity, and quotient isomorphism are stated in dependency items.
-/

public section

universe u

namespace Ch7

/-- Example 7.6.15 (1). For a field `F` and a finite family of points `x : Fin k → F` (the source's
`x₁, …, x_k`), the map `ρ : F[X] ⟶ F^{×k}`, `g ↦ (g(x₁), …, g(x_k))`, is the ring homomorphism
`RingHom.pi (fun i ↦ Polynomial.evalRingHom (x i))` into the product ring `Fin k → F`. -/
noncomputable def example_7_6_15_evalMap (F : Type u) [Field F] (k : ℕ) (x : Fin k → F) :
    Polynomial F →+* (Fin k → F) :=
  RingHom.pi fun i ↦ Polynomial.evalRingHom (x i)

/-- Example 7.6.15 (2). Value rule for `ρ`: on `g : F[X]` the map sends `g` to the full tuple of
values `fun i ↦ g(x i)`, i.e. `fun i ↦ Polynomial.eval (x i) g`. -/
theorem example_7_6_15_evalMap_apply (F : Type u) [Field F] (k : ℕ) (x : Fin k → F)
    (g : Polynomial F) :
    example_7_6_15_evalMap F k x g = fun i ↦ Polynomial.eval (x i) g :=
  sorry

/-- Example 7.6.15 (3). Coordinate rule for `ρ`: the `i`-th coordinate of `ρ g` is the evaluation
`g(x i)`, i.e. `Polynomial.eval (x i) g`. -/
theorem example_7_6_15_evalMap_coordinate (F : Type u) [Field F] (k : ℕ) (x : Fin k → F)
    (g : Polynomial F) (i : Fin k) :
    example_7_6_15_evalMap F k x g i = Polynomial.eval (x i) g :=
  sorry

/-- Example 7.6.15 (4). Single-point evaluation is recovered from `ρ` by composing with the `i`-th
coordinate projection `Pi.evalRingHom (fun _ ↦ F) i`: the composition `F[X] →+* F` is
`Polynomial.evalRingHom (x i)`. -/
theorem example_7_6_15_evalMap_comp_coordinate (F : Type u) [Field F] (k : ℕ)
    (x : Fin k → F) (i : Fin k) :
    (Pi.evalRingHom (fun _ ↦ F) i).comp (example_7_6_15_evalMap F k x) =
      Polynomial.evalRingHom (x i) :=
  sorry

end Ch7

end
