/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Theorem 7.4.7: Lagrange interpolation

Shoup, §7.5 (source Theorem 7.15). Let `F` be a field, let `x₁, …, x_k` be distinct elements of
`F`, and let `y₁, …, y_k` be arbitrary elements of `F`. Then there is a unique `g ∈ F[X]` with
`deg(g) < k` and `g(x_i) = y_i` for all `i`, namely
`g = ∑_i y_i * ∏_{j ≠ i} (X - x_j) / ∏_{j ≠ i} (x_i - x_j)`.

Mathlib owns this polynomial as `Lagrange.interpolate s x y : F[X]`, linear in the value function
`y`. The nodes are indexed by an arbitrary finite set `s : Finset ι` with distinctness as
`Set.InjOn x s`, and `k = #s`. The labeled declarations below are thin source-facing bridges: the
existence/degree/value clause, the uniqueness clause, the closed formula (with `j ≠ i` rendered as
`j ∈ s.erase i`), and the characteristic `↔` property. All theorem bodies are `:= sorry`: this is
the statement stage.
-/

public section

universe u v

open Polynomial Finset

namespace Ch7

variable {F : Type u} [Field F] {ι : Type v} [DecidableEq ι]

/-- Theorem 7.4.7 (1). For distinct nodes `x` on a finite set `s` and
arbitrary values `y`, the polynomial `Lagrange.interpolate s x y` has degree `< #s` and takes the
value `y i` at `x i` for every `i ∈ s`. -/
theorem lagrangeInterpolateDegreeEval (s : Finset ι) (x y : ι → F)
    (hx : Set.InjOn x s) :
    (Lagrange.interpolate s x y).degree < (s.card : WithBot ℕ) ∧
      ∀ i ∈ s, (Lagrange.interpolate s x y).eval (x i) = y i := ⟨Lagrange.degree_interpolate_lt y hx, fun _ hi => Lagrange.eval_interpolate_at_node y hx hi⟩

/-- Theorem 7.4.7 (2). Uniqueness of the interpolant: any polynomial `g` with
`deg(g) < #s` and `g(x i) = y i` for all `i ∈ s` equals `Lagrange.interpolate s x y`. -/
theorem lagrangeInterpolateUnique (s : Finset ι) (x y : ι → F) (hx : Set.InjOn x s)
    {g : Polynomial F} (hdeg : g.degree < (s.card : WithBot ℕ))
    (hval : ∀ i ∈ s, g.eval (x i) = y i) : g = Lagrange.interpolate s x y := Lagrange.eq_interpolate_of_eval_eq y hx hdeg hval

/-- Theorem 7.4.7 (3). The interpolant is the closed Lagrange sum
`∑ i ∈ s, C (y i / ∏ j ∈ s.erase i, (x i - x j)) * ∏ j ∈ s.erase i, (X - C (x j))`, i.e. the
source formula `g = ∑_i y_i ∏_{j ≠ i} (X - x_j) / ∏_{j ≠ i} (x_i - x_j)`. -/
theorem lagrangeInterpolateFormula (s : Finset ι) (x y : ι → F) :
    Lagrange.interpolate s x y =
      ∑ i ∈ s, C (y i / ∏ j ∈ s.erase i, (x i - x j)) *
        ∏ j ∈ s.erase i, (X - C (x j)) := Lagrange.interpolate_eq_sum y

/-- Theorem 7.4.7 (4). For distinct nodes `x`, a polynomial `g` has degree
`< #s` and interpolates `y` on `s` if and only if `g = Lagrange.interpolate s x y`. -/
theorem lagrangeInterpolateEqIff (s : Finset ι) (x y : ι → F) (hx : Set.InjOn x s)
    {g : Polynomial F} :
    (g.degree < (s.card : WithBot ℕ) ∧ ∀ i ∈ s, g.eval (x i) = y i) ↔
      g = Lagrange.interpolate s x y := Lagrange.eq_interpolate_iff y hx

end Ch7

/-! Canonical mathlib API used by the bridges above. -/

#check @Lagrange.interpolate
#check @Lagrange.eval_interpolate_at_node
#check @Lagrange.degree_interpolate_lt
#check @Lagrange.interpolate_eq_sum
#check @Lagrange.eq_interpolate_of_eval_eq
#check @Lagrange.eq_interpolate_iff
#check @Lagrange.funEquivDegreeLT
