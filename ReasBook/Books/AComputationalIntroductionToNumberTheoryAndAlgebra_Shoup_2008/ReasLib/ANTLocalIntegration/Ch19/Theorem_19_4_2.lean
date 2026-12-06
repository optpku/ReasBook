/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Finiteness

/-! Theorem 19.4.2 is book Theorem 19.16, recovered from the original text:
for nonzero α of order r in a finite extension, [F(α):F] is ord_r(#F). -/
@[expose] public section
namespace Ch19.FiniteField
universe u v
variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Finite E]
  [Algebra F E]

/-- The Frobenius on the simple extension is determined by its action on its generator.
This gives the exponent characterization used in the printed proof. -/
private theorem power_card_eq_self_iff_minpoly_natDegree_dvd (α : E) (n : ℕ) :
    α ^ (Fintype.card F ^ n) = α ↔ (minpoly F α).natDegree ∣ n := by
  letI : Module.Finite F E := Module.Finite.of_finite
  have integral : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  let S := IntermediateField.adjoin F ({α} : Set E)
  let a : S := IntermediateField.AdjoinSimple.gen F α
  let σ := FiniteField.frobeniusAlgHom F S
  have apply_power : ↑((σ ^ n) a) = α ^ (Fintype.card F ^ n) := by
    change S.subtype ((σ ^ n) a) = _
    rw [congrFun (AlgHom.coe_pow σ n) a, FiniteField.coe_frobeniusAlgHom, pow_iterate, map_pow]
    rfl
  have fixes_iff : α ^ (Fintype.card F ^ n) = α ↔ σ ^ n = 1 := by
    rw [← apply_power]
    constructor
    · intro h
      apply (IntermediateField.adjoin.powerBasis integral).algHom_ext
      rw [IntermediateField.adjoin.powerBasis_gen]
      exact Subtype.ext h
    · intro h
      rw [h]
      rfl
  rw [fixes_iff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgHom,
    IntermediateField.adjoin.finrank integral]

private theorem card_pow_modEq_iff_minpoly_natDegree_dvd (α : E) (hα : α ≠ 0) (n : ℕ) :
    (Fintype.card F ^ n ≡ 1 [MOD orderOf (Units.mk0 α hα)]) ↔
      (minpoly F α).natDegree ∣ n := by
  rw [← pow_eq_pow_iff_modEq (x := Units.mk0 α hα), pow_one,
    ← power_card_eq_self_iff_minpoly_natDegree_dvd (F := F) α n]
  constructor
  · intro h
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val h
  · intro h
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using h

theorem natDegree_minpoly_eq_orderOf_card (α : E) (hα : α ≠ 0)
    (hqr : Nat.Coprime (Fintype.card F) (orderOf (Units.mk0 α hα))) :
    (minpoly F α).natDegree = orderOf (ZMod.unitOfCoprime (Fintype.card F) hqr) := by
  let u := ZMod.unitOfCoprime (Fintype.card F) hqr
  have unit_order (n : ℕ) :
      orderOf u ∣ n ↔ Fintype.card F ^ n ≡ 1 [MOD orderOf (Units.mk0 α hα)] := by
    rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
    constructor
    · intro h
      simpa only [u, Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] using
        congrArg Units.val h
    · intro h
      apply Units.ext
      simpa only [u, Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] using h
  have order_iff (n : ℕ) : orderOf u ∣ n ↔ (minpoly F α).natDegree ∣ n :=
    (unit_order n).trans (card_pow_modEq_iff_minpoly_natDegree_dvd (F := F) α hα n)
  exact Nat.dvd_antisymm ((order_iff _).mp dvd_rfl) ((order_iff _).mpr dvd_rfl)

theorem card_coprime_element_order (α : E) (hα : α ≠ 0) :
    Nat.Coprime (Fintype.card F) (orderOf (Units.mk0 α hα)) := by
  letI : Module.Finite F E := Module.Finite.of_finite
  have hd : orderOf (Units.mk0 α hα) ∣ Nat.card E - 1 := by
    simpa only [Nat.card_units] using orderOf_dvd_natCard (Units.mk0 α hα)
  apply Nat.Coprime.of_dvd_right hd
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  apply (Nat.coprime_pow_left_iff (Module.finrank_pos (R := F) (M := E)) ..).mp
  rw [Nat.coprime_self_sub_right (m := 1) (Nat.one_le_pow _ _ Fintype.card_pos)]
  exact Nat.coprime_one_right _

theorem natDegree_minpoly_dvd_iff_modEq (α : E) (hα : α ≠ 0)
    (hqr : Nat.Coprime (Fintype.card F) (orderOf (Units.mk0 α hα))) (n : ℕ) :
    (Fintype.card F ^ n ≡ 1 [MOD orderOf (Units.mk0 α hα)]) ↔
      (minpoly F α).natDegree ∣ n := by
  exact card_pow_modEq_iff_minpoly_natDegree_dvd (F := F) α hα n
end Ch19.FiniteField
