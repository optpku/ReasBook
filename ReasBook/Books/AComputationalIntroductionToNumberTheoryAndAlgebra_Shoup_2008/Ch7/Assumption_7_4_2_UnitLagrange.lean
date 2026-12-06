/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Unit-normalised Lagrange sums over a commutative ring

Concrete Lagrange interpolation data over an arbitrary commutative ring `R`: the factor
`∏ j ∈ s.erase i, (X - C (x j))` omitted at node `i`, explicit unit normalisers `ι → Rˣ` together
with their defining specification, and the normalised summing polynomial
`∑ i ∈ s, C (y i * (u i)⁻¹) * ∏ j ∈ s.erase i, (X - C (x j))`.

All normalised data is explicit; only value theorems are deferred to the statement stage.
-/

public section

universe u v

open Polynomial Finset

namespace Ch7

variable {R : Type u} [CommRing R]

/-- The nodal factor with node `i` omitted: `∏ j ∈ s.erase i, (X - C (x j))`, the polynomial
vanishing at every selected node other than `x i`. -/
noncomputable def eraseNodal {ι : Type v} [DecidableEq ι] (s : Finset ι) (x : ι → R) (i : ι) :
    Polynomial R :=
  ∏ j ∈ s.erase i, (X - C (x j))

/-- The erased nodal factor is the full nodal polynomial of the remaining nodes. -/
theorem eraseNodal_eq_nodal_erase {ι : Type v} [DecidableEq ι] (s : Finset ι) (x : ι → R)
    (i : ι) : eraseNodal s x i = Lagrange.nodal (s.erase i) x := sorry

/-- For nodes with pairwise unit differences, the product of the differences from `x i` to the
other selected nodes is a unit of `R`. -/
theorem isUnit_erase_prod_sub {ι : Type v} [DecidableEq ι] {s : Finset ι} {x : ι → R}
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) {i : ι} (hi : i ∈ s) :
    IsUnit (∏ j ∈ s.erase i, (x i - x j)) := sorry

/-- A choice of unit normalisers for node products: `u i` is a unit of `R` whose underlying
element is `∏ j ∈ s.erase i, (x i - x j)`. The data is an explicit map `ι → Rˣ`; the agreement with
the node product is stated separately in `nodeProductUnit_spec`. Callers needing proof-independent
normalisers should pass them explicitly to `unitLagrangePolynomial` instead. -/
noncomputable def nodeProductUnit {ι : Type v} [DecidableEq ι] (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) : ι → Rˣ :=
  fun i ↦
    if hi : i ∈ s then
      (IsUnit.prod_iff.mpr (fun j hj ↦ hunit i hi j (mem_of_mem_erase hj)
        (Ne.symm (ne_of_mem_erase hj)))).unit
    else 1

/-- Specification of `nodeProductUnit`: at a selected node its underlying element is the node
product `∏ j ∈ s.erase i, (x i - x j)`. -/
theorem nodeProductUnit_spec {ι : Type v} [DecidableEq ι] {s : Finset ι} {x : ι → R}
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) {i : ι} (hi : i ∈ s) :
    Units.val (nodeProductUnit s x hunit i) = ∏ j ∈ s.erase i, (x i - x j) := sorry

/-- Pairwise unit node differences yield an explicit map of unit normalisers `ι → Rˣ` whose
underlying values are the erased node products. -/
theorem exists_nodeProductUnit {ι : Type v} [DecidableEq ι] (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) :
    ∃ u : ι → Rˣ, ∀ i ∈ s, Units.val (u i) = ∏ j ∈ s.erase i, (x i - x j) := sorry

/-- The normalised Lagrange sum over a commutative ring, driven by explicit inverse unit data `u`:
`∑ i ∈ s, C (y i * (u i)⁻¹) * ∏ j ∈ s.erase i, (X - C (x j))`. No division is used, so no field
structure is needed on `R`. -/
noncomputable def unitLagrangePolynomial {ι : Type v} [DecidableEq ι] (s : Finset ι)
    (x y : ι → R) (u : ι → Rˣ) : Polynomial R :=
  ∑ i ∈ s, C (y i * Units.val ((u i)⁻¹)) * eraseNodal s x i

/-- The erased nodal factor evaluates at node `x i` to the product of the differences. -/
theorem eraseNodal_eval {ι : Type v} [DecidableEq ι] {s : Finset ι} {x : ι → R} {i : ι}
    (hi : i ∈ s) : (eraseNodal s x i).eval (x i) = ∏ j ∈ s.erase i, (x i - x j) := sorry

/-- When the explicit unit data normalise the node products, the normalised Lagrange sum takes
the prescribed value `y i` at the node `x i`. -/
theorem unitLagrangePolynomial_eval {ι : Type v} [DecidableEq ι] {s : Finset ι} {x y : ι → R}
    {u : ι → Rˣ} (hu : ∀ i ∈ s, Units.val (u i) = ∏ j ∈ s.erase i, (x i - x j)) {i : ι}
    (hi : i ∈ s) : (unitLagrangePolynomial s x y u).eval (x i) = y i := sorry

end Ch7

end
