/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Proposition 16.17.2: elementary observations on `D[X]` over an integral domain

Source (Shoup, Proposition 16.17.2). For an integral domain `D`:

1. `D[X]` is an integral domain, and the units in `D[X]` are precisely the units in `D`;
2. an element `a ∈ D` is irreducible in `D` if and only if it is irreducible in `D[X]`;
3. for `c ∈ D` and `f = ∑ i, cᵢ X^i ∈ D[X]`, `c ∣ f` if and only if `c ∣ cᵢ` for all `i`.

Translation. The three observations are split into the atomic labeled entries
`propositions_16_17_2_units` (1), `propositions_16_17_2_irreducible` (2), and
`propositions_16_17_2_coeff_dvd` (3). The integral-domain structure on `D[X]` in part 1 is
supplied by the canonical instance `Polynomial.instDomain`, available by instance search
under `[IsDomain D]`; it is not restated as a redundant conjunct. The units and
coefficientwise divisibility clauses are mathlib's `Polynomial.isUnit_iff` and
`Polynomial.C_dvd_iff_dvd_coeff`; the constant-irreducibility clause is the reusable bridge
`Polynomial.irreducible_C_iff`.
-/

open Polynomial

public section

variable {D : Type u}

/-- For an integral domain `R`, an element `a` is irreducible in `R` if and only if the
constant polynomial `C a` is irreducible in `R[X]`. -/
theorem Polynomial.irreducible_C_iff [CommRing D] [IsDomain D] (a : D) :
    Irreducible (C a : D[X]) ↔ Irreducible a :=
  sorry

/-- **Proposition 16.17.2** (1): let `D` be an integral domain. Then `D[X]` is an integral
domain — this is the canonical instance `Polynomial.instDomain`, available by instance
search — and the units of `D[X]` are precisely the constants `C a` with `a` a unit of `D`. -/
theorem propositions_16_17_2_units [CommRing D] [IsDomain D] (f : D[X]) :
    IsUnit f ↔ ∃ a : D, IsUnit a ∧ C a = f :=
  Polynomial.isUnit_iff

/-- **Proposition 16.17.2** (2): let `D` be an integral domain and `a ∈ D`. Then `a` is
irreducible in `D` if and only if the constant polynomial `C a` is irreducible in `D[X]`. -/
theorem propositions_16_17_2_irreducible [CommRing D] [IsDomain D] (a : D) :
    Irreducible (C a : D[X]) ↔ Irreducible a :=
  sorry

/-- **Proposition 16.17.2** (3): let `D` be an integral domain, `c ∈ D` and
`f = ∑ i, cᵢ X^i ∈ D[X]`. Then `C c ∣ f` (that is, `c ∣ f` in `D[X]`) if and only if
`c ∣ cᵢ` for all `i`, i.e. `C c ∣ f ↔ ∀ i, c ∣ f.coeff i`. This is mathlib's
`Polynomial.C_dvd_iff_dvd_coeff`. -/
theorem propositions_16_17_2_coeff_dvd [CommRing D] [IsDomain D] (c : D) (f : D[X]) :
    C c ∣ f ↔ ∀ i : ℕ, c ∣ f.coeff i :=
  sorry
