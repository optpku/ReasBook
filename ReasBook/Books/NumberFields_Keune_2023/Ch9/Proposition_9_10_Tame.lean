/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_10_Odd
public import NumberFields_Keune_2023.Ch7.Proposition_7_120
public import NumberFields_Keune_2023.Ch7.Theorem_7_122
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public noncomputable section
open scoped NumberField Pointwise IsMulCommutative
open NumberField NumberFieldText.Ch7 NFUnique IntermediateField
set_option backward.isDefEq.respectTransparency false
namespace NFPrimary
set_option maxHeartbeats 1900000 in
lemma tame_bound (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (q : ℕ) [Fact q.Prime] (hn : ¬q ∣ Module.finrank ℚ L)
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span ({(q:ℤ)} : Set ℤ))] :
    Nat.card (P.inertia Gal(L/ℚ)) ∣ q-1 := by
  let J := Ideal.span ({(q:ℤ)} : Set ℤ)
  have hq := (Fact.out : q.Prime)
  have h := Nat.prime_iff_prime_int.mp hq
  have hj : J ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr h.ne_zero
  letI hp : J.IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  letI : J.IsMaximal := hp.isMaximal hj
  let e : (ℤ ⧸ J) ≃+* ZMod q := Int.quotientSpanNatEquivZMod q
  letI : CharP (ℤ ⧸ J) q := charP_of_injective_ringHom e.symm.toRingHom.injective q
  have hw := (wildInertia_p_group_sylow_and_decomposition_solvable
    (G := Gal(L/ℚ)) J hj P q).1
  have hc : Nat.card ((P^2).inertia Gal(L/ℚ)) = 1 := hw.card_eq_or_dvd.resolve_right (fun hd =>
    hn (by rw [← IsGalois.card_aut_eq_finrank]; exact hd.trans (Subgroup.card_subgroup_dvd_card _)))
  have hb : (P^2).inertia Gal(L/ℚ) = ⊥ :=
    (Subgroup.eq_of_le_of_card_ge bot_le (by simpa using hc.le)).symm
  have ht : AbelianTameDecomposition (G := Gal(L/ℚ)) P := by
    unfold AbelianTameDecomposition
    infer_instance
  obtain ⟨D,⟨d⟩⟩ := tame_inertia_embeds_in_base_residue_units J P ht
  have he : Nat.card (ℤ ⧸ J)ˣ = q - 1 := by
    rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  rw [← he, Subgroup.card_eq_card_quotient_mul_card_subgroup
    (((P^2).inertia Gal(L/ℚ)).subgroupOf (P.inertia Gal(L/ℚ))), Nat.card_congr d.toEquiv]
  have hh : ((P^2).inertia Gal(L/ℚ)).subgroupOf (P.inertia Gal(L/ℚ)) = ⊥ := by simp [hb]
  rw [hh, Subgroup.card_bot, mul_one]
  exact D.card_subgroup_dvd_card

open Ideal IsGaloisGroup
lemma inertia_le_smul
    (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (P : Ideal (𝓞 L)) (σ : Gal(L/ℚ)) :
    P.inertia Gal(L/ℚ) ≤ (σ • P).inertia Gal(L/ℚ) := by
  intro τ hτ x
  change τ • x - x ∈ σ • P
  have hx : τ • (σ⁻¹ • x) - σ⁻¹ • x ∈ P := hτ (σ⁻¹ • x)
  rw [← smul_inv_smul σ x, ← mul_smul τ σ, mul_comm τ σ,
    mul_smul, ← smul_sub]
  simpa using hx

set_option maxHeartbeats 1900000 in
lemma fixed_unram (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (q : ℕ) [Fact q.Prime]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span ({(q:ℤ)} : Set ℤ))] :
    Algebra.IsUnramifiedIn (𝓞 (fixedField (P.inertia Gal(L/ℚ)))) (Ideal.span ({(q:ℤ)} : Set ℤ)) := by
  apply (unr_iff L _ q Fact.out).mpr
  intro Q hQ
  rw [fixingSubgroup_fixedField]
  let J := Ideal.span ({(q:ℤ)} : Set ℤ)
  have h := Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)
  have hj : J ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr h.ne_zero
  letI hp : J.IsPrime := (Ideal.span_singleton_prime h.ne_zero).mpr h
  letI : J.IsMaximal := hp.isMaximal hj
  letI : Q.IsPrime := hQ.1
  letI : Q.LiesOver J := hQ.2
  obtain ⟨σ,hσ⟩ := exists_smul_eq_of_isGaloisGroup (p := J) (P := Q) (Q := P) (G := Gal(L/ℚ))
  rw [← hσ]; exact inertia_le_smul L Q σ
end NFPrimary
