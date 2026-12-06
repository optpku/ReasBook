/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Linarith

@[expose] public section
open Polynomial
namespace ANTLocal.Ch17.UnitDivisionMachine

variable {R : Type*} [CommRing R]

/-- Scale by the inverse of the actual leading coefficient. -/
noncomputable def normalize (h : R[X]) (u : IsUnit h.leadingCoeff) : R[X] :=
  C (↑(u.unit⁻¹) : R) * h

private theorem inv_mul_leading (h : R[X]) (u : IsUnit h.leadingCoeff) :
    (↑(u.unit⁻¹) : R) * h.leadingCoeff = 1 := by
  calc
    _ = (↑(u.unit⁻¹) : R) * ↑u.unit := congrArg (fun x : R => (↑(u.unit⁻¹) : R) * x) u.unit_spec.symm
    _ = 1 := congrArg Units.val (inv_mul_cancel u.unit)

theorem normalize_degree (h : R[X]) (u : IsUnit h.leadingCoeff) :
    (normalize h u).degree = h.degree := by
  unfold normalize
  apply degree_C_mul_of_isUnit
  exact (u.unit⁻¹).isUnit

theorem normalize_monic (h : R[X]) (u : IsUnit h.leadingCoeff) :
    (normalize h u).Monic := by
  change (normalize h u).leadingCoeff = 1
  rw [leadingCoeff, natDegree, normalize_degree, ← natDegree, normalize, coeff_C_mul]
  exact inv_mul_leading h u

theorem normalize_quotient [Nontrivial R] (g h : R[X]) (u : IsUnit h.leadingCoeff) :
    let h₀ := normalize h u
    let q := C (↑(u.unit⁻¹) : R) * (g /ₘ h₀)
    let r := g %ₘ h₀
    g = h*q+r ∧ r.degree < h.degree ∧ q.degree = (g /ₘ h₀).degree := by
  dsimp only
  constructor
  · rw [← mul_assoc, mul_comm h _, ← normalize, add_comm]
    exact (modByMonic_add_div g (normalize h u)).symm
  · constructor
    · rw [← normalize_degree h u]
      exact degree_modByMonic_lt g (normalize_monic h u)
    · exact degree_C_mul_of_isUnit (u.unit⁻¹).isUnit _

/-- The machine's descending pivot count is bounded by the canonical
length of the quotient, including the representation of zero. -/
theorem quotient_slot_count [Nontrivial R] (g h : R[X]) (u : IsUnit h.leadingCoeff) :
    let h₀ := normalize h u
    let q := C (↑(u.unit⁻¹) : R) * (g /ₘ h₀)
    max (g.natDegree+1) h.natDegree - h.natDegree ≤ q.natDegree+1 := by
  let h₀ := normalize h u
  let q₀ := g /ₘ h₀
  let q := C (↑(u.unit⁻¹) : R) * q₀
  change max (g.natDegree+1) h.natDegree - h.natDegree ≤ q.natDegree+1
  have mono : h₀.Monic := normalize_monic h u
  have he : h₀.degree = h.degree := normalize_degree h u
  have hnat : h₀.natDegree = h.natDegree := congrArg (WithBot.unbotD 0) he
  have qnat : q.natDegree = q₀.natDegree := by
    exact congrArg (WithBot.unbotD 0) (degree_C_mul_of_isUnit (u.unit⁻¹).isUnit q₀)
  by_cases hg : g = 0
  · simp only [hg, natDegree_zero] at *
    omega
  by_cases smaller : g.degree < h₀.degree
  · rw [degree_eq_natDegree hg, degree_eq_natDegree mono.ne_zero, Nat.cast_lt, hnat] at smaller
    omega
  · have hq : q₀ ≠ 0 := fun eq => smaller ((divByMonic_eq_zero_iff mono).mp eq)
    have degrees := degree_add_divByMonic mono (le_of_not_gt smaller)
    change h₀.degree + q₀.degree = g.degree at degrees
    rw [degree_eq_natDegree hg, degree_eq_natDegree mono.ne_zero, degree_eq_natDegree hq,
      ← Nat.cast_add, Nat.cast_inj, hnat, ← qnat] at degrees
    omega

/-- The inverse, divisor scaling, pivot updates, quotient rescaling and
remainder scan have a total charge bounded by the source product. -/
theorem division_stage_charge (e slots quotientWidth : ℕ)
    (positive : 0 < quotientWidth) (slot_bound : slots ≤ quotientWidth) :
    1 + (e+1) + 2*e*slots + slots + e ≤ 5*(e+1)*quotientWidth := by
  have h₁ := Nat.mul_le_mul_left (2*e) slot_bound
  have h₂ : e+1 ≤ (e+1)*quotientWidth := by
    simpa using Nat.mul_le_mul_left (e+1) (show 1 ≤ quotientWidth by omega)
  nlinarith only [h₁, h₂, slot_bound, positive, Nat.zero_le e, Nat.zero_le slots,
    Nat.zero_le quotientWidth]

/-- The quotient occupies every slot of the descending division except in
the empty quotient case, whose canonical dense representation has one cell. -/
theorem quotient_width [Nontrivial R] (g h : R[X]) (u : IsUnit h.leadingCoeff) :
    let h₀ := normalize h u
    let q := C (↑(u.unit⁻¹) : R) * (g /ₘ h₀)
    q.natDegree+1 = max (max (g.natDegree+1) h.natDegree - h.natDegree) 1 := by
  let h₀ := normalize h u
  let q₀ := g /ₘ h₀
  let q := C (↑(u.unit⁻¹) : R) * q₀
  change q.natDegree+1 = max (max (g.natDegree+1) h.natDegree - h.natDegree) 1
  have mono : h₀.Monic := normalize_monic h u
  have hnat : h₀.natDegree = h.natDegree :=
    congrArg (WithBot.unbotD 0) (normalize_degree h u)
  have qnat : q.natDegree = q₀.natDegree :=
    congrArg (WithBot.unbotD 0) (degree_C_mul_of_isUnit (u.unit⁻¹).isUnit q₀)
  rw [qnat]
  by_cases hg : g = 0
  · simp only [q₀, hg, zero_divByMonic, natDegree_zero]
    omega
  by_cases smaller : g.degree < h₀.degree
  · have qzero : q₀ = 0 := (divByMonic_eq_zero_iff mono).2 smaller
    rw [qzero, natDegree_zero]
    rw [degree_eq_natDegree hg, degree_eq_natDegree mono.ne_zero, Nat.cast_lt, hnat] at smaller
    omega
  · have hq : q₀ ≠ 0 := fun eq => smaller ((divByMonic_eq_zero_iff mono).mp eq)
    have degrees := degree_add_divByMonic mono (le_of_not_gt smaller)
    change h₀.degree + q₀.degree = g.degree at degrees
    rw [degree_eq_natDegree hg, degree_eq_natDegree mono.ne_zero, degree_eq_natDegree hq,
      ← Nat.cast_add, Nat.cast_inj, hnat] at degrees
    omega

/-- A low-degree remainder fits in its prescribed bank, with one output cell
reserved for zero even when the divisor is constant. -/
theorem remainder_width_bound {r : R[X]} {e : ℕ} (fit : r.degree < (e : WithBot ℕ)) :
    r.natDegree + 1 ≤ max e 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [degree_eq_natDegree hr, Nat.cast_lt] at fit
    omega

end ANTLocal.Ch17.UnitDivisionMachine
