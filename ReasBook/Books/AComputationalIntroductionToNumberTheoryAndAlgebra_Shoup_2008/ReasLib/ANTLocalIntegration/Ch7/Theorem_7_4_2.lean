/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Theorem 7.4.2: division with remainder in `R[X]`

Shoup, §7.2.2 "Basic properties of polynomial rings": let `R` be a ring. For all
`g h ∈ R[X]` with `h ≠ 0` and `lc(h) ∈ Rˣ`, there exist unique `q r ∈ R[X]` such that
`g = h * q + r` and `deg r < deg h`.

The source's `lc(h) ∈ Rˣ` is the hypothesis `IsUnit h.leadingCoeff` in the main theorem.
When the leading coefficient is presented by an explicit unit `u` with `lc h = u`, the canonical
quotient and remainder are the monic-division data `g /ₘ (h * C (u⁻¹ : R))` and
`g %ₘ (h * C (u⁻¹ : R))`, which form a pair `DivModByLCUnit g h u`. The identity and degree bound
for that pair are companions of the main theorem, and `divModByLCUnit_monic` records the monic-case
specialization to mathlib's `Polynomial.divByMonic` / `Polynomial.modByMonic`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

open Polynomial

/-- The monicization `h * C (u⁻¹ : R)` of a polynomial whose leading coefficient is the unit `u`. -/
noncomputable def lcMonic (R : Type u) [CommRing R] (h : Polynomial R) (u : Rˣ) :
    Polynomial R :=
  h * Polynomial.C (Units.val (u⁻¹))

/-- If `lc h = u` for a unit `u`, the monicization `h * C (u⁻¹ : R)` is monic. -/
theorem lcMonic_monic {R : Type u} [CommRing R] {h : Polynomial R} (u : Rˣ)
    (hu : h.leadingCoeff = (u : R)) : (lcMonic R h u).Monic :=
  by
    unfold Monic lcMonic
    rw [leadingCoeff_mul_C_of_isUnit (u⁻¹).isUnit, hu]
    simp

/-- For `h ≠ 0` with `lc h = u`, monicization preserves the degree:
`deg (h * C (u⁻¹ : R)) = deg h`. -/
theorem lcMonic_degree {R : Type u} [CommRing R] {h : Polynomial R} (h_ne_zero : h ≠ 0)
    (u : Rˣ) (hu : h.leadingCoeff = (u : R)) : (lcMonic R h u).degree = h.degree :=
  degree_mul_C_of_isUnit (u⁻¹).isUnit h

/-- The canonical quotient and remainder of `g` by `h` with leading coefficient the unit `u`:
divide `g` by the monicization `h * C (u⁻¹ : R)` using mathlib's monic division. -/
noncomputable def DivModByLCUnit (R : Type u) [CommRing R] (g h : Polynomial R) (u : Rˣ) :
    Polynomial R × Polynomial R :=
  (C (Units.val u⁻¹) * (g /ₘ lcMonic R h u), g %ₘ lcMonic R h u)

/-- The canonical quotient `g /ₘ (h * C (u⁻¹ : R))`. -/
noncomputable def quotientByLCUnit (R : Type u) [CommRing R] (g h : Polynomial R) (u : Rˣ) :
    Polynomial R :=
  (DivModByLCUnit R g h u).1

/-- The canonical remainder `g %ₘ (h * C (u⁻¹ : R))`. -/
noncomputable def remainderByLCUnit (R : Type u) [CommRing R] (g h : Polynomial R) (u : Rˣ) :
    Polynomial R :=
  (DivModByLCUnit R g h u).2

/-- The canonical quotient is the monic-division quotient by the monicization of `h`. -/
theorem quotientByLCUnit_apply {R : Type u} [CommRing R] (g h : Polynomial R) (u : Rˣ) :
    quotientByLCUnit R g h u = C (Units.val u⁻¹) * (g /ₘ lcMonic R h u) :=
  by simp [quotientByLCUnit, DivModByLCUnit]

/-- The canonical remainder is the monic-division remainder by the monicization of `h`. -/
theorem remainderByLCUnit_apply {R : Type u} [CommRing R] (g h : Polynomial R) (u : Rˣ) :
    remainderByLCUnit R g h u = g %ₘ lcMonic R h u :=
  by simp [remainderByLCUnit, DivModByLCUnit]

/-- Theorem 7.4.2. Let `R` be a ring. For all `g h ∈ R[X]` with `h ≠ 0` and
`lc(h) ∈ Rˣ`, there exist unique `q r ∈ R[X]` such that `g = h * q + r` and
`deg r < deg h`. -/
theorem theorem_7_4_2_div_mod_unique {R : Type u} [CommRing R] (g h : Polynomial R)
    (h_ne_zero : h ≠ 0) (h_lc_unit : IsUnit h.leadingCoeff) :
    ∃! qr : Polynomial R × Polynomial R,
      g = h * qr.1 + qr.2 ∧ qr.2.degree < h.degree :=
  by
    letI : Nontrivial R := Nontrivial.of_polynomial_ne h_ne_zero
    obtain ⟨u, hu⟩ := h_lc_unit
    let m := h * C (Units.val u⁻¹)
    have hl : h.leadingCoeff * (C (Units.val u⁻¹) : Polynomial R).leadingCoeff = 1 := by
      simp [← hu]
    have hl0 : h.leadingCoeff * (C (Units.val u⁻¹) : Polynomial R).leadingCoeff ≠ 0 := by
      rw [hl]
      exact one_ne_zero
    have hm : m.Monic := by
      change (h * C (Units.val u⁻¹)).leadingCoeff = 1
      exact (leadingCoeff_mul' hl0).trans hl
    have hd : m.degree = h.degree := by
      dsimp [m]
      rw [degree_mul' hl0]
      simp
    have hx : m * C (u : R) = h := by
      simp [m, mul_assoc, ← C_mul]
    refine ⟨(C (Units.val u⁻¹) * (g /ₘ m), g %ₘ m), ⟨?_, ?_⟩, ?_⟩
    · simpa [m, mul_assoc, add_comm] using (modByMonic_add_div g m).symm
    · rw [← hd]
      exact degree_modByMonic_lt g hm
    · rintro ⟨q, r⟩ ⟨heq, hdeg⟩
      have hp : r + m * (C (u : R) * q) = g := by
        rw [← mul_assoc, hx, add_comm]
        exact heq.symm
      have hrd : r.degree < m.degree := by simpa only [hd] using hdeg
      obtain ⟨hq, hr⟩ := div_modByMonic_unique (C (u : R) * q) r hm ⟨hp, hrd⟩
      apply Prod.ext
      · change q = C (Units.val u⁻¹) * (g /ₘ m)
        rw [hq]
        simp [← mul_assoc, ← C_mul]
      · exact hr.symm

/-- The canonical pair `DivModByLCUnit g h u` realizes the source equality: if `lc h = u` with
`h ≠ 0`, then `g = h * q + r` for the canonical quotient `q` and remainder `r`. -/
theorem DivModByLCUnit_add {R : Type u} [CommRing R] (g h : Polynomial R) (h_ne_zero : h ≠ 0)
    (u : Rˣ) (hu : h.leadingCoeff = (u : R)) :
    g = h * quotientByLCUnit R g h u + remainderByLCUnit R g h u :=
  by
    simpa [quotientByLCUnit, remainderByLCUnit, DivModByLCUnit, lcMonic,
      mul_assoc, mul_left_comm, mul_comm, add_comm] using
      (Polynomial.modByMonic_add_div g (lcMonic R h u)).symm

/-- The canonical remainder satisfies the source degree bound `deg r < deg h`. -/
theorem remainderByLCUnit_degree_lt {R : Type u} [CommRing R] (g h : Polynomial R)
    (h_ne_zero : h ≠ 0) (u : Rˣ) (hu : h.leadingCoeff = (u : R)) :
    (remainderByLCUnit R g h u).degree < h.degree :=
  by
    letI : Nontrivial R := Nontrivial.of_polynomial_ne h_ne_zero
    rw [remainderByLCUnit_apply, ← lcMonic_degree h_ne_zero u hu]
    exact degree_modByMonic_lt g (lcMonic_monic u hu)

/-- Uniqueness in explicit `q r` form: any pair with `g = h * q + r` and `deg r < deg h`
agrees with the canonical quotient and remainder. -/
theorem eq_quotient_remainder_of_add {R : Type u} [CommRing R] (g h q r : Polynomial R)
    (h_ne_zero : h ≠ 0) (u : Rˣ) (hu : h.leadingCoeff = (u : R))
    (h_add : g = h * q + r) (h_deg : r.degree < h.degree) :
    q = quotientByLCUnit R g h u ∧ r = remainderByLCUnit R g h u :=
  by
    let m := lcMonic R h u
    have hm : m.Monic := lcMonic_monic u hu
    have hd : m.degree = h.degree := lcMonic_degree h_ne_zero u hu
    have hx : m * C (u : R) = h := by
      simp [m, lcMonic, mul_assoc, ← C_mul]
    have hp : r + m * (C (u : R) * q) = g := by
      rw [← mul_assoc, hx, add_comm]
      exact h_add.symm
    have hrd : r.degree < m.degree := by simpa only [hd] using h_deg
    obtain ⟨hq, hr⟩ := div_modByMonic_unique (C (u : R) * q) r hm ⟨hp, hrd⟩
    constructor
    · rw [quotientByLCUnit_apply]
      change q = C (Units.val u⁻¹) * (g /ₘ m)
      rw [hq]
      simp [← mul_assoc, ← C_mul]
    · exact hr.symm

/-- In the monic case (`u = 1`), the canonical quotient is mathlib's `g /ₘ h` and the canonical
remainder is mathlib's `g %ₘ h`. -/
theorem divModByLCUnit_one {R : Type u} [CommRing R] (g h : Polynomial R) :
    quotientByLCUnit R g h 1 = g /ₘ h ∧ remainderByLCUnit R g h 1 = g %ₘ h :=
  by simp [quotientByLCUnit, remainderByLCUnit, DivModByLCUnit, lcMonic]

end Ch7

end

/- Main labeled entry for this item: Shoup Theorem 7.4.2 (§7.2.2), recorded under the item label
`Theorem 7.4.2`. The source-facing declaration `Ch7.theorem_7_4_2_div_mod_unique` states existence
and uniqueness of `q r ∈ R[X]` with `g = h * q + r` and `deg r < deg h` for `h ≠ 0` with
`lc(h) ∈ Rˣ`. The companions expose the canonical quotient/remainder pair by monic division by the
monicization `h * C (u⁻¹ : R)` for an explicit unit `u` with `lc h = u`, together with its add
identity, degree bound, uniqueness, and monic specialization. -/
#check @Ch7.theorem_7_4_2_div_mod_unique
#check @Ch7.DivModByLCUnit
#check @Ch7.DivModByLCUnit_add
#check @Ch7.remainderByLCUnit_degree_lt
#check @Ch7.eq_quotient_remainder_of_add
#check @Ch7.divModByLCUnit_one
#check @Ch7.lcMonic_monic
#check @Ch7.lcMonic_degree
#check @Polynomial.divByMonic
#check @Polynomial.modByMonic
#check @Polynomial.modByMonic_add_div
#check @Polynomial.div_modByMonic_unique
#check @Polynomial.degree_modByMonic_lt
