/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exercise 15.2.4 (foundation): reduction of exponent vectors modulo `q`

Shoup, §15.2 *An algorithm for discrete logarithms*. For exponent vectors
`vᵢ = (eᵢ₁, …, eᵢ_k) ∈ ℤ^k`, the second stage of Algorithm SEDL works with the images
`v̄ᵢ := ([eᵢ₁]_q, …, [eᵢ_k]_q)` in `(ℤ_q)^k`. This module owns the coordinatewise reduction
`redExponent` and the general-modulus dependence predicate `redCoefficientDependence`, which
generalizes `Ch15.sefCoefficientDependence` from `ZMod 2` to `ZMod q`.
-/

public section

namespace Ch15

/-- The image `v̄ = ([e₁]_q, …, [eₖ]_q)` in `(ZMod q)^k` of the exponent vector `e ∈ ℤ^k`. -/
abbrev redExponent (q k : ℕ) (e : Fin k → ℤ) : Fin k → ZMod q :=
  fun j ↦ (e j : ZMod q)

/-- Defining companion for `redExponent`: each coordinate is the reduction modulo `q`. -/
theorem redExponent_apply (q k : ℕ) (e : Fin k → ℤ) (j : Fin k) :
    redExponent q k e j = (e j : ZMod q) :=
  rfl

/-- A coefficient vector `c` is a linear dependence among the reduced vectors `v` over
`ZMod q` when it is nonzero and `∑ᵢ cᵢ • vᵢ = 0` in `(ZMod q)^k`. -/
abbrev redCoefficientDependence (q k : ℕ) (c : Fin (k + 1) → ZMod q)
    (v : Fin (k + 1) → Fin k → ZMod q) : Prop :=
  c ≠ 0 ∧ ∑ i, c i • v i = 0

/-- Defining companion for `redCoefficientDependence`: nonzero coefficients with vanishing
`ZMod q`-weighted sum. -/
theorem redCoefficientDependence_iff (q k : ℕ) (c : Fin (k + 1) → ZMod q)
    (v : Fin (k + 1) → Fin k → ZMod q) :
    redCoefficientDependence q k c v ↔ c ≠ 0 ∧ ∑ i, c i • v i = 0 :=
  Iff.rfl

end Ch15
