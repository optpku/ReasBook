/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

open Polynomial

/-!
# Division with remainder for polynomials with unit leading coefficient (source §17.1, Algorithm 17.1.2)

Reusable foundation for `Ch17/Algorithm_17_1_2.lean` (source §17.1 "Basic arithmetic",
Algorithm 17.1.2 "division"). Given

> `g = ∑_{i=0}^{k-1} aᵢ Xⁱ ∈ R[X]` and `h = ∑_{i=0}^{ℓ-1} bᵢ Xⁱ ∈ R[X]` with `b_{ℓ-1} = lc(h) ∈ R*`,

the source wants to compute `q, r ∈ R[X]` with `g = h · q + r` and `deg(r) < deg(h)`, and gives a
running time `O(ℓ · (k - ℓ + 1))` in the number of operations in `R`.

The existence of the pair `(q, r)` with that value identity and degree bound is the statement of
Theorem 17.1(iii) of the same section, and the source claims Algorithm 17.1.2 computes it in the
stated time. This module owns the source-faithful *correctness* surface: the unit-leading-coefficient
side condition `IsUnit h.leadingCoeff` — the source's `lc(h) ∈ R*`, which is exactly the hypothesis
of Theorem 17.1(iii) and covers the present algorithm's `b_{ℓ-1} ∈ R*` — together with the concrete
canonical pair, its defining equations, uniqueness, the zero-remainder/divisibility companion, and
the small case `k < ℓ`.

Mathlib already owns the canonical division data for a *monic* divisor:
`Polynomial.divByMonic` (`/ₘ`), `Polynomial.modByMonic` (`%ₘ`) and their companions
`Polynomial.modByMonic_add_div`, `Polynomial.div_modByMonic_unique`,
`Polynomial.degree_modByMonic_lt`, `Polynomial.modByMonic_eq_zero_iff_dvd`. The source's unit
leading coefficient is turned into a monic one by `h.unit⁻¹ • h`
(`Polynomial.monic_of_isUnit_leadingCoeff_inv_smul`), and the canonical pair for the source's
divisor `h` is read off from the monic pair via the identity `h.unit • (h.unit⁻¹ • h) = h`
(`Polynomial.smul_unit_inv_smul`, which holds for any invertible scalar). Everything here is stated
over an arbitrary `CommRing R` with the side condition `IsUnit h.leadingCoeff`; the monic case is the
specialization `h.leadingCoeff = 1`.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [CommRing R]

/-- The canonical quotient of `g ∈ R[X]` by the divisor `h ∈ R[X]` whose leading coefficient is a
unit (`lc(h) ∈ R*`, the source's side condition `b_{ℓ-1} ∈ R*`): the quotient of the monic
normalization `h.unit⁻¹ • h = lc(h)⁻¹ • h` given by mathlib's `Polynomial.divByMonic`. This is a
genuine `R[X]`-valued datum, not a proof obligation, and it is the `q` of `g = h · q + r`. -/
noncomputable def unitLcDiv (g h : R[X]) (hunit : IsUnit h.leadingCoeff) : R[X] :=
  g /ₘ hunit.unit⁻¹ • h

/-- The canonical remainder of `g ∈ R[X]` on division by the divisor `h ∈ R[X]` with
`lc(h) ∈ R*`: the remainder of the monic normalization `lc(h)⁻¹ • h` given by mathlib's
`Polynomial.modByMonic`. This is the `r` of `g = h · q + r`, and it carries the source's degree
bound `deg(r) < deg(h)`. -/
noncomputable def unitLcMod (g h : R[X]) (hunit : IsUnit h.leadingCoeff) : R[X] :=
  g %ₘ hunit.unit⁻¹ • h

/-- Clause (1), the concrete value identity: for `g, h ∈ R[X]` with `lc(h) ∈ R*` — the source's
hypothesis `b_{ℓ-1} ∈ R*` on the divisor `h = ∑ᵢ bᵢ Xⁱ` — the canonical quotient and remainder
`unitLcDiv g h hunit`, `unitLcMod g h hunit` reconstruct `g` as `h · q + r`. The pair is read off from the
monic-normalization identity `Polynomial.modByMonic_add_div` through `h.unit • h.unit⁻¹ • h = h`, so
no witness is hidden behind a choice: the `q`, `r` are the explicit conservative declarations
`unitLcDiv` and `unitLcMod`. -/
theorem unitLcDiv_add_unitLcMod (g h : R[X]) (hunit : IsUnit h.leadingCoeff) :
    h * unitLcDiv g h hunit + unitLcMod g h hunit = g :=
  sorry

/-- Clause (1), the degree bound: for `g, h ∈ R[X]` with `lc(h) ∈ R*`, the canonical remainder
`unitLcMod g h hunit` of `g` by the source's divisor `h = ∑ᵢ bᵢ Xⁱ` (`i = 0, …, ℓ-1`) has degree strictly
below `deg(h)`, the source's `deg(r) < ℓ - 1 = deg(h)`. Read off from
`Polynomial.degree_modByMonic_lt` for the monic normalization `h.unit⁻¹ • h`. -/
theorem unitLcMod_degree_lt (g h : R[X]) (hunit : IsUnit h.leadingCoeff) :
    (unitLcMod g h hunit).degree < h.degree :=
  sorry

/-- Clause (1) as a single source-faithful existence statement: for `g, h ∈ R[X]` with
`lc(h) ∈ R*` — the source's hypothesis `b_{ℓ-1} ∈ R*` — there exist `q, r ∈ R[X]` with
`g = h · q + r` and `deg(r) < deg(h)`. This is the source's "we want to compute polynomials
`q, r` such that `g = h q + r`, where `deg(r) < ℓ - 1`", with `ℓ = len(h)` so that `deg(h) = ℓ - 1`.
The witnesses are the concrete `unitLcDiv g h hunit` and `unitLcMod g h hunit`, exposed by
`unitLcDiv_add_unitLcMod` and `unitLcMod_degree_lt`. -/
theorem exists_unitLcDivMod (g h : R[X]) (hunit : IsUnit h.leadingCoeff) :
    ∃ q r : R[X], g = h * q + r ∧ r.degree < h.degree :=
  sorry

/-- Uniqueness/recognition companion: the pair `(unitLcDiv g h hunit, unitLcMod g h hunit)` is the *unique*
pair of polynomials with the source's two defining properties, so any `q, r ∈ R[X]` satisfying the
value identity `g = h · q + r` and the degree bound `deg(r) < deg(h)` coincide with the canonical
pair. This is `Polynomial.div_modByMonic_unique` transported across the monic normalization
`h.unit⁻¹ • h` of the source's unit-leading-coefficient divisor. -/
theorem unitLcDivMod_unique (g h q r : R[X]) (hunit : IsUnit h.leadingCoeff)
    (hval : g = h * q + r) (hdeg : r.degree < h.degree) :
    q = unitLcDiv g h hunit ∧ r = unitLcMod g h hunit :=
  sorry

/-- Exact-division companion: for `g, h ∈ R[X]` with `lc(h) ∈ R*`, the remainder of `g` on division
by `h` vanishes exactly when `h` divides `g`, in which case `g = h · q` for the canonical quotient.
This is `Polynomial.modByMonic_eq_zero_iff_dvd` transported across the monic normalization of the
source's divisor, and it is the `r = 0` view of the source's `g = h q + r`. -/
theorem unitLcMod_eq_zero_iff_dvd (g h : R[X]) (hunit : IsUnit h.leadingCoeff) :
    unitLcMod g h hunit = 0 ↔ h ∣ g :=
  sorry

/-- Clause (2), the small case: if `k < ℓ`, i.e. `deg(g) < deg(h)` (the source's `k = len(g)`,
`ℓ = len(h)`), then the division is trivial — one may simply take the quotient `q = 0` and the
remainder `r = g`, and this pair satisfies both defining properties `g = h · 0 + g` and
`deg(g) < deg(h)`. The source's "If `k < ℓ`, we can simply set `q ← 0` and `r ← g`". -/
theorem exists_unitLcDivMod_of_degree_lt (g h : R[X]) (hunit : IsUnit h.leadingCoeff)
    (hkℓ : g.degree < h.degree) :
    ∃ r : R[X], g = h * 0 + r ∧ r = g ∧ r.degree < h.degree :=
  sorry

end PolyQuotient

-- Canonical division anchors reused by this correctness surface, plus the new unit-lc pair.
#check Polynomial.divByMonic
#check Polynomial.modByMonic
#check Polynomial.modByMonic_add_div
#check Polynomial.div_modByMonic_unique
#check Polynomial.degree_modByMonic_lt
#check Polynomial.modByMonic_eq_zero_iff_dvd
#check Polynomial.monic_of_isUnit_leadingCoeff_inv_smul
#check PolyQuotient.unitLcDiv
#check PolyQuotient.unitLcMod
#check PolyQuotient.unitLcDiv_add_unitLcMod
#check PolyQuotient.unitLcMod_degree_lt
#check PolyQuotient.exists_unitLcDivMod
#check PolyQuotient.unitLcDivMod_unique
#check PolyQuotient.unitLcMod_eq_zero_iff_dvd
#check PolyQuotient.exists_unitLcDivMod_of_degree_lt

end
