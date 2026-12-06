/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_8_1
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Reduced representatives for polynomial congruences (Shoup, Theorem 16.17)

Source (Shoup, §16.4, p. 435), printed as Theorem 16.17. For `g, f ∈ F[X]` with `f ≠ 0` there is
a unique `z ∈ F[X]` with `z ≡ g (mod f)` and `deg z < deg f`, namely `z := g mod f`.

This module owns the reusable core: the uniqueness of reduced representatives
(`Ch16.PolynomialModEq.eq_of_degree_lt`) and the bundled datum `Polynomial.ReducedRepresentative`
(a reduced representative together with the quotient witnessing `r + f * q = g`), with its
membership API and the concrete remainder–quotient pair `(g %ₘ f, g /ₘ f)` for a monic modulus.
The source-facing existence, uniqueness, and value statements live in
`Ch16/Theorem_16_8_1.lean`.
-/

@[expose] public section

open Polynomial

namespace Ch16

variable {R : Type u} [CommRing R]

/-- Congruent polynomials of degree below the degree of a modulus with unit leading coefficient coincide. This is the
uniqueness half of Shoup's Theorem 16.17: at most one `z` with `z ≡ g (mod f)` and
`deg z < deg f` exists. -/
theorem PolynomialModEq.eq_of_degree_lt {f z z' : R[X]} (hf : IsUnit f.leadingCoeff)
    (hz : degree z < degree f) (hz' : degree z' < degree f)
    (h : PolynomialModEq f z z') : z = z' :=
  sorry

end Ch16

namespace Polynomial

variable {R : Type u} [CommRing R]

/-- A reduced representative of `g` modulo `f`: a polynomial `r` with `r ≡ g (mod f)` and
`deg r < deg f`, together with a quotient `q` witnessing `r + f * q = g`. This is data: it stores
the concrete polynomials `r` and `q`, while all conditions on them are propositions. -/
structure ReducedRepresentative (f g r q : R[X]) : Type u where
  /-- `r` is congruent to `g` modulo `f`, stated as the divisibility `f ∣ g - r` so that this
  field contains no existential witness. -/
  modEq : f ∣ g - r
  /-- The degree of the representative is smaller than the degree of the modulus. -/
  deg_lt : degree r < degree f
  /-- The quotient clears the representative: `r + f * q = g`. -/
  quot_eq : r + f * q = g

/-- The membership form of `ReducedRepresentative`: the four conditions of a reduced
representative read off a bundled witness. -/
theorem ReducedRepresentative.apply {f g r q : R[X]} (h : ReducedRepresentative f g r q) :
    Ch16.PolynomialModEq f g r ∧ f ∣ g - r ∧ degree r < degree f ∧ r + f * q = g :=
  ⟨(Ch16.PolynomialModEq.iff_dvd f g r).mpr h.modEq, h.modEq, h.deg_lt, h.quot_eq⟩

/-- The concrete reduced representative of `g` modulo a monic `f`: mathlib's remainder `g %ₘ f`
together with the quotient `g /ₘ f`. This is the source's `z := g mod f` in bundled form. The
nontriviality of the coefficient ring is passed explicitly because the degree bound is only
meaningful in a nontrivial ring. -/
def isReducedRepresentative (f g : R[X]) (hf : f.Monic) (hR : Nontrivial R) :
    ReducedRepresentative f g (g %ₘ f) (g /ₘ f) where
  modEq := ⟨g /ₘ f, by rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]⟩
  deg_lt := degree_modByMonic_lt g hf
  quot_eq := modByMonic_add_div g f

end Polynomial

namespace Polynomial

variable {R : Type u} [CommRing R] [Nontrivial R]

/-- Uniqueness of reduced representatives modulo a monic nonzero polynomial: a pair `(z, q)` is a
reduced representative `ReducedRepresentative f g z q` exactly when it is the pair
`(g %ₘ f, g /ₘ f)`. -/
theorem isReducedRepresentative_iff_modByMonic {f g z q : R[X]} (hf : f ≠ 0) (hfM : f.Monic) :
    Nonempty (ReducedRepresentative f g z q) ↔ z = g %ₘ f ∧ q = g /ₘ f :=
  sorry

end Polynomial

end
