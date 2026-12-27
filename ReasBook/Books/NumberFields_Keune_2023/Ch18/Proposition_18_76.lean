/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import NumberFields_Keune_2023.Ch18.Lemma_18_64
public import NumberFields_Keune_2023.Ch17.Corollary_17_78
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Different

/-! # Proposition 18.44 · Keune, *Number Fields* -/

@[expose] public section

open scoped BigOperators NumberField nonZeroDivisors

namespace NumberField

open scoped Classical in
theorem normRelation_prod_differentIdeal_zpow_eq_one_18_76
    {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : Subgroup Gal(L/K) →₀ ℤ) (hn : IsNormRelation n) :
    ∏ H ∈ n.support,
      (differentIdeal (𝓞 (IntermediateField.fixedField H)) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) ^ n H = 1 := by
  classical
  let ramGroup (q : Ideal (𝓞 L)) (i : ℤ) : Subgroup Gal(L/K) :=
    (q ^ (i + 1).toNat).inertia Gal(L/K)
  have hvanish (q : Ideal (𝓞 L)) (hq : q ≠ ⊤) :
      ∃ t : ℕ, ∀ i ≥ t, ramGroup q (i : ℤ) = ⊥ := by
    have excludes (g : Gal(L/K)) : ∃ k : ℕ, g ∈ ramGroup q (k : ℤ) → g = 1 := by
      by_contra! hn
      have hx (x : 𝓞 L) : g • x = x := by
        apply sub_eq_zero.mp
        apply (Submodule.mem_bot (R := 𝓞 L)).mp
        rw [← Ideal.iInf_pow_eq_bot_of_isDomain q hq]
        apply Ideal.mem_iInf.mpr
        intro n
        exact Ideal.pow_le_pow_right (by omega : n ≤ ((n : ℤ) + 1).toNat) ((hn n).1 x)
      apply (hn 0).2
      have he : g.toRingHom = (1 : Gal(L/K)).toRingHom := by
        apply IsFractionRing.ringHom_ext (A := 𝓞 L)
        intro x
        exact congrArg (fun z : 𝓞 L ↦ (z : L)) (hx x)
      ext x
      exact DFunLike.congr_fun he x
    choose k hk using excludes
    refine ⟨Finset.univ.sup k, fun n hn ↦ le_antisymm ?_ bot_le⟩
    intro g hg
    apply (Subgroup.mem_bot).mpr
    apply hk g
    intro x
    have hk_le : k g ≤ n := (Finset.le_sup (Finset.mem_univ g) : k g ≤ Finset.univ.sup k).trans hn
    exact Ideal.pow_le_pow_right (by omega) (hg x)
  have hsum (Z : Subgroup Gal(L/K)) :
      ∑ H ∈ n.support, n H * (Nat.card (Z ⊓ H : Subgroup Gal(L/K)) : ℤ) = 0 := by
    letI : (Z.subgroupOf Z).Normal := by
      rw [Subgroup.subgroupOf_self]
      infer_instance
    have hcyc : IsCyclic (Z ⧸ Z.subgroupOf Z) := by
      refine ⟨⟨1, fun x => ?_⟩⟩
      induction x using QuotientGroup.induction_on with
      | _ z =>
        have hz : (z : Z ⧸ Z.subgroupOf Z) = 1 := by
          rw [QuotientGroup.eq_one_iff]
          exact z.property
        rw [hz]
        exact Subgroup.one_mem (Subgroup.zpowers (1 : Z ⧸ Z.subgroupOf Z))
    have hall := normRelation_sum_relIndex_eq_zero Z Z le_rfl hcyc n hn 1 (one_dvd _)
    refine Eq.trans ?_ hall
    refine Finset.sum_subset ?_ ?_
    · intro H _
      simp [Subgroup.relIndex_self]
    · intro H _ hH
      have hzero : n H = 0 := by
        simpa [Finsupp.mem_support_iff] using hH
      rw [hzero, zero_mul]
  have hsum₀ : ∑ H ∈ n.support, n H = 0 := by
    simpa using hsum ⊥
  have hcard (q : Ideal (𝓞 L)) (H : Subgroup Gal(L/K)) (i : ℕ) :
      Nat.card (Ramification.primeRamificationGroupAt
        (K := IntermediateField.fixedField H) (L := L) q (i : ℤ)) =
      Nat.card (ramGroup q (i : ℤ) ⊓ H :
        Subgroup Gal(L/K)) := by
    let E := IntermediateField.fixedField H
    let e : H ≃* Gal(L/E) := IntermediateField.subgroupEquivAlgEquiv H
    let U := Ramification.primeRamificationGroupAt (K := E) (L := L) q (i : ℤ)
    let V := ramGroup q (i : ℤ)
    have hm (σ : H) : e σ ∈ U ↔ σ.val ∈ V := by
      change (∀ x : 𝓞 L, e σ • x - x ∈ q ^ ((i : ℤ) + 1).toNat) ↔
        (∀ x : 𝓞 L, σ.val • x - x ∈ q ^ ((i : ℤ) + 1).toNat)
      have hact (x : 𝓞 L) : (e σ) • x = σ.val • x := by
        apply RingOfIntegers.coe_injective
        rfl
      simp only [hact]
    let f : ↥U ≃ ↥(V ⊓ H : Subgroup Gal(L/K)) :=
      { toFun := fun σ =>
          ⟨(e.symm σ.val).val,
            (hm (e.symm σ.val)).mp (by
              rw [e.apply_symm_apply]
              exact σ.property),
            (e.symm σ.val).property⟩
        invFun := fun τ =>
          ⟨e ⟨τ.val, τ.property.2⟩,
            (hm ⟨τ.val, τ.property.2⟩).mpr τ.property.1⟩
        left_inv := fun σ => Subtype.ext (e.apply_symm_apply σ.val)
        right_inv := fun τ => Subtype.ext
          (congrArg (fun σ : H => σ.val)
            (e.symm_apply_apply ⟨τ.val, τ.property.2⟩)) }
    exact Nat.card_congr f
  let D (H : Subgroup Gal(L/K)) : Ideal (𝓞 L) :=
    differentIdeal (𝓞 (IntermediateField.fixedField H)) (𝓞 L)
  have hD (H : Subgroup Gal(L/K)) : D H ≠ 0 := by
    let E := IntermediateField.fixedField H
    change differentIdeal (𝓞 E) (𝓞 L) ≠ ⊥
    apply differentIdeal_ne_bot
  let I (H : Subgroup Gal(L/K)) : FractionalIdeal (𝓞 L)⁰ L :=
    (D H : FractionalIdeal (𝓞 L)⁰ L) ^ n H
  have hI (H : Subgroup Gal(L/K)) : I H ≠ 0 := by
    unfold I
    apply zpow_ne_zero
    intro h
    rw [FractionalIdeal.coeIdeal_eq_zero] at h
    exact hD H h
  change (∏ H ∈ n.support, I H) = 1
  have hprod : (∏ H ∈ n.support, I H) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun H _ => hI H)
  have hc (q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
      FractionalIdeal.count L q (∏ H ∈ n.support, I H) = 0 := by
    rw [FractionalIdeal.count_prod L q n.support I (fun H _ => hI H)]
    obtain ⟨t, ht⟩ := hvanish q.asIdeal q.isMaximal.ne_top
    let Z (i : ℕ) : Subgroup Gal(L/K) :=
      ramGroup q.asIdeal (i : ℤ)
    have hexp (H : Subgroup Gal(L/K)) :
        FractionalIdeal.count L q (I H) =
          n H * ∑ i ∈ Finset.range t,
            ((Nat.card (Z i ⊓ H : Subgroup Gal(L/K)) : ℤ) - 1) := by
      let E := IntermediateField.fixedField H
      let p := q.asIdeal.under (𝓞 E)
      letI : q.asIdeal.IsPrime := q.isPrime
      have hp : p.IsPrime := by
        unfold p
        infer_instance
      have hover : q.asIdeal.LiesOver p := by
        unfold p
        infer_instance
      have hrel := Ramification.globalDifferentExponent_eq_tsum_ramificationGroupAt
        (K := E) (L := L) (p := p) hp q.asIdeal q.isMaximal hover
      have hNat : (Associates.mk q.asIdeal).count (Associates.mk (D H)).factors =
          ∑ i ∈ Finset.range t, (Nat.card (Z i ⊓ H : Subgroup Gal(L/K)) - 1) := by
        refine hrel.trans ?_
        calc
          _ = ∑' i : ℕ, (Nat.card (Z i ⊓ H : Subgroup Gal(L/K)) - 1) := by
            refine tsum_congr fun i => ?_
            exact congrArg (fun a : ℕ => a - 1) (hcard q.asIdeal H i)
          _ = _ := by
            refine tsum_eq_sum fun i hi => ?_
            have hit : t ≤ i := Nat.le_of_not_gt (by
              simpa only [Finset.mem_range] using hi)
            have hz : Z i = ⊥ := ht i hit
            simp [hz]
      have hInt : ((Associates.mk q.asIdeal).count (Associates.mk (D H)).factors : ℤ) =
          ∑ i ∈ Finset.range t,
            ((Nat.card (Z i ⊓ H : Subgroup Gal(L/K)) : ℤ) - 1) := by
        rw [hNat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpos : 1 ≤ Nat.card (Z i ⊓ H : Subgroup Gal(L/K)) := Nat.card_pos
        rw [Nat.cast_sub hpos, Nat.cast_one]
      unfold I
      rw [FractionalIdeal.count_zpow L q, FractionalIdeal.count_coe L q (hD H), hInt]
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum (Z i), hsum₀, sub_zero]
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L hprod]
  simp [hc]

end NumberField
