/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_10
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Theorem 9.10 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField
open NFPrimary IntermediateField
set_option backward.isDefEq.respectTransparency false
universe u
set_option maxHeartbeats 1800000 in
lemma inside_by_degree (d : ℕ) (K : Type u) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (hd : Module.finrank ℚ K = d) : Inside K := by
  induction d using Nat.strong_induction_on generalizing K with
  | h d ih =>
    have hc : Nat.card Gal(K/ℚ) = d := (IsGalois.card_aut_eq_finrank ℚ K).trans hd
    have hpos : 0 < d := hd ▸ Module.finrank_pos
    by_cases h1 : d = 1
    · exact primary 2 K (IsPGroup.of_card (n := 0) (by rw [hc,h1,pow_zero]))
    by_cases hh : IsPrimePow d
    · obtain ⟨p,k,hp,_,he⟩ := (isPrimePow_nat_iff d).mp hh
      letI : Fact p.Prime := ⟨hp⟩
      exact primary p K (IsPGroup.of_card (hc.trans he.symm))
    obtain ⟨p,hp,q,hq,hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ d)).mp hh
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    letI : Fact p.Prime := ⟨pp⟩
    letI : Fact q.Prime := ⟨qp⟩
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := Gal(K/ℚ)) p (hc.symm ▸ pd)
    obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' (G := Gal(K/ℚ)) q (hc.symm ▸ qd)
    let H := Subgroup.zpowers a
    let J := Subgroup.zpowers b
    have he : Nat.card H = p := (Nat.card_zpowers a).trans ha
    have hf : Nat.card J = q := (Nat.card_zpowers b).trans hb
    have hfix (U : Subgroup Gal(K/ℚ)) (hu : 1 < Nat.card U) : Inside (fixedField U) := by
      let F := fixedField U
      letI : IsAbelianGalois ℚ F := IsAbelianGalois.of_algHom F.val
      have ht : Module.finrank ℚ F < d := by
        have hm := Module.finrank_mul_finrank ℚ (fixedField U) K
        rw [finrank_fixedField_eq_card,hd] at hm
        have hf : 0 < Module.finrank ℚ F := Module.finrank_pos
        exact (show Module.finrank ℚ F < Module.finrank ℚ F * Nat.card U by nlinarith).trans_eq hm
      exact ih _ ht F rfl
    have hdj : Disjoint H J := Subgroup.disjoint_of_coprime_natCard
      (by rw [he,hf];exact (Nat.coprime_primes pp qp).mpr hpq)
    have hs : fixedField H ⊔ fixedField J = ⊤ := by
      rw [← IsGalois.fixedField_fixingSubgroup (fixedField H ⊔ fixedField J),
        fixingSubgroup_sup,fixingSubgroup_fixedField,fixingSubgroup_fixedField,
        hdj.eq_bot,fixedField_bot]
    exact combine K _ _ hs (hfix H (he.symm ▸ pp.one_lt)) (hfix J (hf.symm ▸ qp.one_lt))

/-- Kronecker-Weber: a finite abelian extension of ℚ embeds over ℚ into
a cyclotomic extension. -/
theorem exists_cyclotomic_algHom (K : Type*) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] :
    ∃ n : ℕ, 0 < n ∧
      ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E),
        IsCyclotomicExtension {n} ℚ E ∧ Nonempty (K →ₐ[ℚ] E) := by
  obtain ⟨n,hn,h⟩ := inside_by_degree _ K rfl
  letI : NeZero n := ⟨hn.ne'⟩
  exact ⟨n,hn,CyclotomicField n ℚ,inferInstance,inferInstance,
    CyclotomicField.isCyclotomicExtension _ _,h⟩

end NumberField
