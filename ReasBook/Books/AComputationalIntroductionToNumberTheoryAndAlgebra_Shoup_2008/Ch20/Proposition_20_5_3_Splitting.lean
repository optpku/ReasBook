/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs

/-!
# Partial factorizations `f = ∏_{h ∈ H} h` and the splitting stage of Algorithm EDF

Reusable foundation for `Ch20/Proposition_20_5_3.lean` (source Proposition 20.5.3, the "basic
splitting strategy" of §20.4.2 "Factoring polynomials: the Cantor–Zassenhaus algorithm", Shoup,
*A Computational Introduction to Number Theory and Algebra*).

The source observes that the equal-degree factorization algorithm proceeds in stages. At any stage
one holds a partial factorization

`f = ∏_{h ∈ H} h`,

where `H` is a set of non-constant monic polynomials of `F[X]`; initially `H = {f}`. Each stage
attempts to get a finer factorization by splitting a current factor `h ∈ H` into two non-trivial
factors `h₁`, `h₂` via the splitting strategy of §20.4.2, replacing `h` by these two factors
(`H ↦ H \ {h} ∪ {h₁, h₂}`). The loop continues until `|H| = r`, the number of distinct monic
irreducible factors of `f`.

This module owns the source's partial factorization as observable data:
`EdFComplexity.PartialFactorization R f` bundles a carrier `carrier : Finset R[X]` (the source's
`H`) together with the product identity `∏_{g ∈ carrier} g = f`, the monic condition on its
members, and the non-constant condition on its members. The stage step is the unbundled relation
`EdFComplexity.PartialFactorization.Refines P Q` (`Q` is obtained from `P` by replacing one factor
`h` by two non-trivial factors), and the termination condition `|H| = r` is
`EdFComplexity.PartialFactorization.IsComplete r P`. Companion API exposes each clause separately:
`ofFactors`, `prod_eq`, `mem_monic`, `mem_nonconstant`, `refines_iff`, `refines_prod`,
`isComplete_iff`, `initial`, `initial_carrier`.

The splitting strategy itself (the polynomial `Mₖ` and the gcd split) is owned by
`EdFComplexity.splittingPoly` in `Ch20/Definition_20_5_8_Splitting.lean`; it is referenced, not
restated, here.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

/-- Proposition 20.5.3 (partial factorization, source "at any stage we have a partial factorization
`f = ∏_{h ∈ H} h`, where `H` is a set of non-constant, monic polynomials"): a partial factorization
of `f ∈ R[X]` is a finite set `carrier` of polynomials (the source's `H`) whose product is `f` and
all of whose members are monic and non-constant.

The carrier `carrier : Finset R[X]` is the observable algorithmic state (the source's set `H`); the
product identity, the monic condition, and the non-constant condition are `Prop`-valued fields. -/
structure PartialFactorization (R : Type u) [CommRing R] (f : R[X]) where
  /-- The source's set `H` of current factors. -/
  carrier : Finset R[X]
  /-- The product identity `∏_{g ∈ carrier} g = f`. -/
  prod : carrier.prod (fun g ↦ g) = f
  /-- Every member of `carrier` is monic. -/
  monic : ∀ g ∈ carrier, g.Monic
  /-- Every member of `carrier` is non-constant. -/
  nonconstant : ∀ g ∈ carrier, g.natDegree ≠ 0

variable {R : Type u} [CommRing R] {f : R[X]}

/-- Structure companion (the structure floor): build a partial factorization of `f` from an explicit
factor set `H` together with a product identity `∏_{g ∈ H} g = f` and the monic and non-constant
conditions on its members. This is the constructor path for the source's `H`, e.g. the initial state
`H = {f}`. -/
def PartialFactorization.ofFactors (H : Finset R[X]) (hprod : H.prod (fun g ↦ g) = f)
    (hmonic : ∀ g ∈ H, g.Monic) (hnonconstant : ∀ g ∈ H, g.natDegree ≠ 0) :
    PartialFactorization R f where
  carrier := H
  prod := hprod
  monic := hmonic
  nonconstant := hnonconstant

/-- Projection companion: the carrier of a partial factorization `P` satisfies the source product
identity `∏_{g ∈ P.carrier} g = f`. -/
theorem PartialFactorization.prod_eq (P : PartialFactorization R f) :
    P.carrier.prod (fun g ↦ g) = f :=
  P.prod

/-- Projection companion: every member of the carrier of a partial factorization is monic, the
source's "monic polynomials" condition. -/
theorem PartialFactorization.mem_monic (P : PartialFactorization R f) {g : R[X]}
    (hg : g ∈ P.carrier) : g.Monic :=
  P.monic g hg

/-- Projection companion: every member of the carrier of a partial factorization is non-constant,
the source's "non-constant" condition. -/
theorem PartialFactorization.mem_nonconstant (P : PartialFactorization R f) {g : R[X]}
    (hg : g ∈ P.carrier) : g.natDegree ≠ 0 :=
  P.nonconstant g hg

/-- Proposition 20.5.3 (splitting stage): `Q` refines `P` when `Q` is obtained from `P` by replacing
one current factor `h ∈ P.carrier` with two non-trivial factors `h₁`, `h₂` that multiply to `h`,
i.e. `Q.carrier = P.carrier.erase h ∪ {h₁, h₂}` with `h = h₁ * h₂`, `h₁ ≠ h₂`, both `h₁`, `h₂` fresh
(not already in `P.carrier.erase h`), non-constant, and non-units. This is the source's stage step
`H ↦ H \ {h} ∪ {h₁, h₂}`. -/
def PartialFactorization.Refines [DecidableEq R[X]] (P Q : PartialFactorization R f) : Prop :=
  ∃ h h₁ h₂ : R[X], h ∈ P.carrier ∧ Q.carrier = (P.carrier.erase h) ∪ {h₁, h₂} ∧
    h = h₁ * h₂ ∧ h₁ ≠ h₂ ∧ h₁ ∉ P.carrier.erase h ∧ h₂ ∉ P.carrier.erase h ∧
    h₁.natDegree ≠ 0 ∧ h₂.natDegree ≠ 0 ∧ ¬ IsUnit h₁ ∧ ¬ IsUnit h₂

/-- Characterization companion for the refinement relation: `P.Refines Q` holds exactly when some
current factor `h ∈ P.carrier` is replaced by two non-trivial factors `h₁`, `h₂` with `h = h₁ * h₂`
and `Q.carrier = (P.carrier.erase h) ∪ {h₁, h₂}`, distinct and fresh for `P.carrier.erase h`. -/
theorem PartialFactorization.refines_iff [DecidableEq R[X]] (P Q : PartialFactorization R f) :
    P.Refines Q ↔ ∃ h h₁ h₂ : R[X], h ∈ P.carrier ∧
      Q.carrier = (P.carrier.erase h) ∪ {h₁, h₂} ∧ h = h₁ * h₂ ∧ h₁ ≠ h₂ ∧
      h₁ ∉ P.carrier.erase h ∧ h₂ ∉ P.carrier.erase h ∧
      h₁.natDegree ≠ 0 ∧ h₂.natDegree ≠ 0 ∧ ¬ IsUnit h₁ ∧ ¬ IsUnit h₂ :=
  sorry

/-- Transport companion: a refinement is again a partial factorization of the same `f`, so the
invariant `∏_{g ∈ Q.carrier} g = f` is preserved across a splitting stage. -/
theorem PartialFactorization.refines_prod [DecidableEq R[X]] (P Q : PartialFactorization R f)
    (h : P.Refines Q) :
    Q.carrier.prod (fun g ↦ g) = f := by
  obtain ⟨h, h₁, h₂, hh, hQ, hmul, hne, h₁s, h₂s, -, -, -, -⟩ :=
    (PartialFactorization.refines_iff P Q).mp h
  rw [hQ, show P.carrier.erase h ∪ {h₁, h₂} = insert h₁ (insert h₂ (P.carrier.erase h)) by
      ext x; simp]
  rw [show ∏ g ∈ insert h₁ (insert h₂ (P.carrier.erase h)), g
      = h₁ * h₂ * ∏ g ∈ P.carrier.erase h, g by
    rw [Finset.prod_insert (show h₁ ∉ insert h₂ (P.carrier.erase h) by simp [h₁s, hne]),
      Finset.prod_insert h₂s, mul_assoc]]
  rw [← hmul]
  exact (Finset.mul_prod_erase P.carrier (fun g ↦ g) hh).trans P.prod

/-- Proposition 20.5.3 (termination surface): `P` is a complete factorization stage with `r` factors
when its carrier has cardinality `r`, the source's stopping condition `|H| = r`. -/
def PartialFactorization.IsComplete (r : ℕ) (P : PartialFactorization R f) : Prop :=
  P.carrier.card = r

/-- Specification companion for the termination condition: `P.IsComplete r` holds exactly when the
carrier has `r` members, making the source's `|H| = r` usable without unfolding (definitional). -/
theorem PartialFactorization.isComplete_iff (r : ℕ) (P : PartialFactorization R f) :
    P.IsComplete r ↔ P.carrier.card = r :=
  sorry

/-- The initial state `H = {f}` of the equal-degree factorization algorithm, available when `f` is
monic and non-constant: the singleton factor set `{f}` with product identity
`∏_{g ∈ {f}} g = f`. This is the source's "initially, `H = {f}`". -/
def PartialFactorization.initial [DecidableEq R[X]] (hm : f.Monic) (hd : f.natDegree ≠ 0) :
    PartialFactorization R f :=
  PartialFactorization.ofFactors {f} (Finset.prod_singleton (fun g ↦ g) f)
    (by simp [hm]) (by simp [hd])

/-- Specification companion for the initial state: the carrier of `PartialFactorization.initial f`
is the singleton `{f}`, the source's initial `H = {f}`. -/
theorem PartialFactorization.initial_carrier [DecidableEq R[X]] (hm : f.Monic)
    (hd : f.natDegree ≠ 0) : (PartialFactorization.initial hm hd).carrier = {f} := by
  unfold PartialFactorization.initial PartialFactorization.ofFactors
  rfl

end EdFComplexity
