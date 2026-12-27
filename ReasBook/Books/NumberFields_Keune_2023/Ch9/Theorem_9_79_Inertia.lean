/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_79_Restriction

@[expose] public noncomputable section
open scoped NumberField Pointwise
open IsCyclotomicExtension.Rat
namespace NFChars
set_option backward.isDefEq.respectTransparency false

variable (N : ℕ) [NeZero N] (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    [IsCyclotomicExtension {N} ℚ L] (p : ℕ) [hp : Fact p.Prime]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma inertia_size :
    Nat.card (Q.inertia Gal(L/ℚ)) = (Ideal.span {(p:ℤ)}).ramificationIdxIn (𝓞 L) := by
  have h0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  haveI h : (Ideal.span {(p:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime h0).mpr (Nat.prime_iff_prime_int.mp hp.out)
  haveI : (Ideal.span {(p:ℤ)}).IsMaximal :=
    h.isMaximal (by simpa [Ideal.span_singleton_eq_bot] using h0)
  exact Ideal.card_inertia_eq_ramificationIdxIn (p := Ideal.span {(p:ℤ)}) (P := Q) (G := Gal(L/ℚ))

set_option maxHeartbeats 1400000 in
lemma inertia_field (k m : ℕ) [NeZero m] (hN : N = p ^ k * m) (hm : ¬p ∣ m)
    (F : IntermediateField ℚ L) [IsAbelianGalois ℚ F] [IsCyclotomicExtension {m} ℚ F] :
    Q.inertia Gal(L/ℚ) = F.fixingSubgroup := by
  haveI hq : (Q.under (𝓞 F)).LiesOver (Ideal.span {(p:ℤ)}) := by
    constructor
    rw [Ideal.under_under, ← Q.over_def (Ideal.span {(p:ℤ)})]
  have htr : (Q.under (𝓞 F)).inertia Gal(F/ℚ) = ⊥ := by
    have hc := inertia_size F p (Q.under (𝓞 F))
    rw [ramificationIdxIn_eq_of_not_dvd p F hm] at hc
    exact (Subgroup.eq_of_le_of_card_ge bot_le (by simpa using hc.le)).symm
  apply Subgroup.eq_of_le_of_card_ge
  · rw [← F.restrictNormalHom_ker, ← Subgroup.map_eq_bot_iff, restrict_I, htr]
  rw [IsGalois.card_fixingSubgroup_eq_finrank, inertia_size L p Q]
  apply le_of_eq
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := F))
  rw [Module.finrank_mul_finrank ℚ F L, IsCyclotomicExtension.finrank L
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)), IsCyclotomicExtension.finrank F
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))]
  cases k with
  | zero =>
    simp only [pow_zero,one_mul] at hN
    rw [ramificationIdxIn_eq_of_not_dvd p L (show ¬p ∣ N by rwa [hN]), mul_one, hN]
  | succ k =>
    rw [ramificationIdxIn_eq N L hN hm, hN, Nat.totient_mul
      ((hp.out.coprime_iff_not_dvd.mpr hm).pow_left _), Nat.totient_prime_pow hp.out
      (Nat.succ_pos k), Nat.succ_sub_one, mul_comm]

end NFChars
