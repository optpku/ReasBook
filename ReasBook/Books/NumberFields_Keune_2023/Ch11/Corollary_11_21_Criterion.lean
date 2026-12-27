/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Corollary_11_21_Extension
public import NumberFields_Keune_2023.Ch11.Corollary_11_21_Frobenius
public import NumberFields_Keune_2023.Ch11.Theorem_11_19

@[expose] public noncomputable section
open scoped WithZero
open IsLocalRing IsDedekindDomain Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1750000 in
lemma criterion {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F]
    (v : Valuation F ℤᵐ⁰) [IsDiscreteValuationRing v.valuationSubring]
    [Finite (ResidueField v.valuationSubring)]
    [IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring]
    (hv : Function.Surjective v) (K : IntermediateField F E) [FiniteDimensional F K]
    (n : ℕ) (hn : 0 < n) :
    IsCyclotomicExtension {Nat.card (ResidueField v.valuationSubring) ^ n - 1} F K ↔
      finrank F K = n ∧ NumberField.LocalField.IsUnramifiedForNormalizedValuation (E := K) v := by
  obtain ⟨w,hw,hfin⟩ := extension v hv K
  let A := v.valuationSubring
  let B := w.valuationSubring
  haveI : v.HasExtension w := hw
  haveI : Module.Finite A B := hfin
  haveI := dvr v w hv
  haveI : Module.IsTorsionFree A B := inferInstanceAs (Module.IsTorsionFree v.integer w.integer)
  haveI : IsFractionRing A F := inferInstanceAs (IsFractionRing v.integer F)
  haveI : IsFractionRing B K := inferInstanceAs (IsFractionRing w.integer K)
  let k := ResidueField A
  let l := ResidueField B
  haveI : Finite l := Module.finite_of_finite k
  let q := Nat.card k
  let m := q ^ n - 1
  have hq : 1 < q := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hqn := one_lt_pow₀ hq hn.ne'
  haveI : NeZero m := ⟨Nat.sub_ne_zero_of_lt hqn⟩
  have hef := ef A B F K
  constructor
  · intro hc
    haveI : IsCyclotomicExtension {m} F K := hc
    have hm : IsUnit (m:A) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      letI := Fintype.ofFinite k
      change residue A ((Nat.card k ^ n - 1 : ℕ) : A) ≠ 0
      rw [map_natCast,Nat.cast_sub hqn.le,Nat.cast_pow,show q = Fintype.card k from Nat.card_eq_fintype_card,
        FiniteField.cast_card_eq_zero,zero_pow hn.ne',Nat.cast_one,zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    obtain ⟨he,x,hx,hg⟩ := cyclo A B F K m hm
    have hm' : IsUnit (m:B) := by simpa using hm.map (algebraMap A B)
    have hr := residue_degree k l n hn (residue B x) (reduce_root hm' hx) (reduce_gen A B hg)
    rw [he,one_mul,hr] at hef
    refine ⟨hef.symm,(IsDiscreteValuationRing.maximalIdeal B).valuation K,
      HeightOneSpectrum.valuation_surjective _ _,fun y => ?_⟩
    rw [power A B F K,he,pow_one,canonical v hv]
  · rintro ⟨hd,t,ht,htx⟩
    have he := unram v w hv t ht htx
    rw [he,one_mul,hd] at hef
    obtain ⟨x,hx,hg⟩ := integral_generator A B he
    haveI : NeZero (Nat.card (ResidueField B) - 1) :=
      ⟨Nat.sub_ne_zero_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)⟩
    have h := field_gen K A B hx hg
    rw [card_pow k l,hef] at h
    exact h
end NFLift
