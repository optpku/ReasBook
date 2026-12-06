/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Quotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_4_2

/-!
# Example 7.5.6: reduced representatives in `R[X]/(f)`

Shoup, §7.3 (Example 7.39): let `f ∈ R[X]` be nonzero with `deg f = ℓ ≥ 0` and `lc(f) ∈ Rˣ`, and let
`E := R[X]/fR[X] = R[X] ⧸ Ideal.span {f}`. By division with remainder (Theorem 7.4.2), for every
`g ∈ R[X]` there is a unique `h ∈ R[X]` with `g ≡ h (mod f)` and `deg h < ℓ`; hence every element
of `E` is uniquely the class `[h]_f` of a polynomial with `deg h < ℓ`.

The reduced remainder is the concrete data `reducedRep g f z = g %ₘ (f * C (z⁻¹ : R))`, computed by
monic division (mathlib `Polynomial.modByMonic`) by the monicization of `f` for an explicit unit `z`
with `lc f = z`. It is a remainder modulo `f * C (z⁻¹ : R)`, not modulo `f`: the class of `g` in
`R[X] ⧸ Ideal.span {f}` is the class of `z • reducedRep g f z`.

The main statement is the existential-uniqueness form; the unique reduced polynomial
`h = z⁻¹ • reducedRep g f z` is available concretely from `reducedRep` and `reducedRep_spec`.

The ambient hypothesis `[Nontrivial R]` is an implicit well-posedness condition: the source's
`deg f = ℓ ≥ 0` presupposes that `R` is not the zero ring, so that a nonzero `f` has a finite
degree and the strict bound `deg h < ℓ` is satisfiable. Over a degenerate ring `R` (where `0 = 1`)
every polynomial has degree `⊥`, no reduced representative exists, and uniqueness fails.
-/

public section

universe u

namespace Ch7

open Polynomial

variable {R : Type u} [CommRing R] [Nontrivial R]

/-- The reduced representative of `g` modulo `f`: the remainder of `g` upon monic division by the
monicization `f * C (z⁻¹ : R)` of `f` with leading coefficient the unit `z`. -/
noncomputable def reducedRep (g f : Polynomial R) (z : Rˣ) : Polynomial R :=
  g %ₘ lcMonic R f z

/-- The monicization `f * C (z⁻¹ : R)` generates the same principal ideal as `f` when `z` is a
unit, because `f = lcMonic R f z * C (z : R)`. -/
theorem span_eq_span_lcMonic (f : Polynomial R) (z : Rˣ) :
    Ideal.span {f} = Ideal.span {lcMonic R f z} :=
  sorry

/-- `reducedRep g f z` is the canonical reduced remainder of `g` modulo the monicization
`f * C (z⁻¹ : R)`: it has degree less than `deg f` (Theorem 7.4.2), and the class of `g` in
`R[X] ⧸ Ideal.span {f}` is the class of `z • reducedRep g f z`. -/
theorem reducedRep_spec (g f : Polynomial R) (f_ne_zero : f ≠ 0) (z : Rˣ)
    (hz : f.leadingCoeff = (z : R)) :
    (reducedRep g f z).degree < f.degree ∧
      Ideal.Quotient.mk (Ideal.span {f}) g =
        Ideal.Quotient.mk (Ideal.span {f}) (reducedRep g f z) :=
  sorry

/-- The reduced representative has degree less than `ℓ` when `deg f = ℓ`. -/
theorem reducedRep_degree_lt (g f : Polynomial R) (f_ne_zero : f ≠ 0) (ℓ : ℕ) (z : Rˣ)
    (hz : f.leadingCoeff = (z : R)) (hfdeg : f.degree = (ℓ : WithBot ℕ)) :
    (reducedRep g f z).degree < (ℓ : WithBot ℕ) :=
  sorry

/-- A polynomial `h` of degree less than `ℓ` whose class modulo `f` is the class of `g` is the
reduced representative of `g`. -/
theorem eq_reducedRep_of_degree_lt (g f h : Polynomial R) (f_ne_zero : f ≠ 0) (ℓ : ℕ) (z : Rˣ)
    (hz : f.leadingCoeff = (z : R)) (hfdeg : f.degree = (ℓ : WithBot ℕ))
    (h_congr : Ideal.Quotient.mk (Ideal.span {f}) g =
      Ideal.Quotient.mk (Ideal.span {f}) h)
    (h_deg : h.degree < (ℓ : WithBot ℕ)) :
    h = reducedRep g f z :=
  sorry

/-- Example 7.5.6. Let `f ∈ R[X]` be nonzero, of degree `ℓ ≥ 0`, with `lc(f) ∈ Rˣ`, and let
`E := R[X] ⧸ Ideal.span {f}`. (1) For every `g ∈ R[X]` there is a unique polynomial `h ∈ R[X]`
with `g ≡ h (mod f)`, i.e. equal classes of `g` and `h` in `E`, and `deg h < ℓ`; this is division
with remainder modulo the monicization of `f`, rescaled by the unit `lc(f) = z`.
(2) Consequently every element `x` of `E` is uniquely the class `[h]_f` of a polynomial `h` of
degree less than `ℓ`. The nonzero hypothesis excludes the zero polynomial, for which `degree` is
`⊥` and the degree bound would be impossible. -/
theorem example_7_5_6_exists_unique_reduced_repr (f : Polynomial R) (ℓ : ℕ) (z : Rˣ)
    (f_ne_zero : f ≠ 0) (hz : f.leadingCoeff = (z : R)) (hfdeg : f.degree = (ℓ : WithBot ℕ)) :
    (∀ g : Polynomial R, ∃! h : Polynomial R,
        Ideal.Quotient.mk (Ideal.span {f}) g = Ideal.Quotient.mk (Ideal.span {f}) h ∧
          h.degree < (ℓ : WithBot ℕ)) ∧
      (∀ x : Polynomial R ⧸ Ideal.span {f}, ∃! h : Polynomial R,
        x = Ideal.Quotient.mk (Ideal.span {f}) h ∧ h.degree < (ℓ : WithBot ℕ)) :=
  sorry

end Ch7

end
