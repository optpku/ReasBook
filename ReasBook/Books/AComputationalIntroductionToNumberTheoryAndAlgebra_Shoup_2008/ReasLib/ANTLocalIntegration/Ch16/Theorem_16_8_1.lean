/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_8_1_Congruence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_8_1_Normalization
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Theorem 16.8.1 (source: Shoup's Theorem 16.17)

Source (Shoup, §16.4, p. 435), printed as Theorem 16.17. Let `g, f ∈ F[X]`, where `f ≠ 0`. Then
there exists a unique `z ∈ F[X]` such that `z ≡ g (mod f)` and `deg z < deg f`, namely
`z := g mod f`. Shoup notes that this corresponds to Theorem 2.5 in the integer case.

Translation. The congruence `z ≡ g (mod f)` is `Ch16.PolynomialModEq f z g` (congruence modulo
the principal ideal `Ideal.span {f}`). The sentence splits into three atomic clauses: existence
(1), uniqueness (2), both stated over any commutative ring with a nonzero modulus since only the
degree bound and divisibility are used, and the value clause (3), which is stated over the field
`F` of the source and uses mathlib's Euclidean remainder `g % f` for the concrete witness
`z := g mod f`. The monic-modulus form `g %ₘ f` is recorded as a companion bridge. The integer
analogue (Theorem 2.5) is only cited and is not formalized here.
-/

@[expose] public section

open Polynomial

namespace Ch16

variable {F : Type u} [Field F]

/-- Theorem 16.8.1 (1) (source: Shoup's Theorem 16.17). For `g, f ∈ F[X]` with `f ≠ 0` there
exists `z ∈ F[X]` with `z ≡ g (mod f)` and `deg z < deg f`. -/
theorem exists_degree_lt_representative (g f : F[X]) (hf : f ≠ 0) :
    ∃ z : F[X], PolynomialModEq f z g ∧ degree z < degree f :=
  sorry

/-- Theorem 16.8.1 (2) (source: Shoup's Theorem 16.17). For `g, f ∈ F[X]` with `f ≠ 0`, the
polynomials `z` with `z ≡ g (mod f)` and `deg z < deg f` are unique. -/
theorem eq_of_degree_lt_representative (g f : F[X]) (hf : f ≠ 0) {z z' : F[X]}
    (hz : PolynomialModEq f z g ∧ degree z < degree f)
    (hz' : PolynomialModEq f z' g ∧ degree z' < degree f) : z = z' :=
  sorry

end Ch16

namespace Ch16

variable {F : Type u} [Field F]

/-- Theorem 16.8.1 (3) (source: Shoup's Theorem 16.17). Over a field `F` and for `f ≠ 0`, the
reduced representative of `g` modulo `f` is the concrete polynomial `z = g % f`: a polynomial `z`
satisfies `z ≡ g (mod f)` and `deg z < deg f` exactly when `z = g % f`. -/
theorem eq_mod_iff_degree_lt_representative (g f : F[X]) (hf : f ≠ 0) (z : F[X]) :
    (PolynomialModEq f z g ∧ degree z < degree f) ↔ z = g % f :=
  sorry

/-- Companion bridge for Theorem 16.8.1: for a monic modulus `f`, a polynomial `z` is a reduced
representative of `g` modulo `f` exactly when `z = g %ₘ f` (the monic-modulus form of the source's
`z := g mod f`; for a non-monic modulus use the normalization `f * C f.leadingCoeff⁻¹`). -/
theorem eq_modByMonic_iff_representative (g f : F[X]) (hf : f ≠ 0) (hfM : f.Monic)
    (z : F[X]) :
    (PolynomialModEq f z g ∧ degree z < degree f) ↔ z = g %ₘ f :=
  sorry

end Ch16

end

-- Canonical mathlib and project owners reused by Theorem 16.8.1.
#check @Polynomial.mod
#check @Polynomial.degree_mod_lt
#check @Polynomial.mod_eq_of_dvd_sub
#check @Polynomial.mod_eq_self_iff
#check @Polynomial.div_modByMonic_unique
#check @Polynomial.modByMonic_add_div
#check @Ch16.PolynomialModEq
#check @Ch16.PolynomialModEq.iff_dvd
#check @Ch16.PolynomialModEq.eq_of_degree_lt
