/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Theorem 7.21 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open IsDedekindDomain

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
variable [IsIntegralClosure S R L] [IsFractionRing S L]

set_option maxHeartbeats 1500000 in
/-- A uniformizer generates a totally ramified extension of DVRs. Use the unique prime,
the rank formula, and residue expansions modulo the base prime; Nakayama then removes
the residual ideal. -/
theorem adjoin_eq_top_of_totallyRamified (𝔮 : HeightOneSpectrum S)
    [𝔮.asIdeal.LiesOver (IsLocalRing.maximalIdeal R)]
    (hram : ∀ 𝔮' ∈ (IsLocalRing.maximalIdeal R).primesOver S,
      𝔮'.ramificationIdx R = Module.finrank K L)
    {ϑ : S} (hval : 𝔮.intValuation ϑ = WithZero.exp (-1 : ℤ)) :
    Algebra.adjoin R ({ϑ} : Set S) = ⊤ := by
  classical
  let p := IsLocalRing.maximalIdeal R
  let q := 𝔮.asIdeal
  haveI : p.IsMaximal := inferInstance
  haveI : q.IsMaximal := 𝔮.isMaximal
  haveI : q.LiesOver p := inferInstance
  have hp : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
  haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 <| by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 <| by
    intro a b hab
    apply FaithfulSMul.algebraMap_injective R L
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap S L) hab
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have hfr : Module.finrank R S = Module.finrank K L := (Algebra.IsAlgebraic.finrank_of_isFractionRing R K S L).symm
  let n := Module.finrank K L
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  have hq : q ∈ p.primesOver S := ⟨inferInstance,inferInstance⟩
  have hsum0 := Ideal.sum_ramification_inertia_eq_finrank (R := R) (S := S) p
  rw [hfr] at hsum0
  have hsum : ∑ Q : p.primesOver S, Q.1.inertiaDeg R = 1 := by
    have htmp : n * (∑ Q : p.primesOver S, Q.1.inertiaDeg R) = n * 1 := by
      rw [Finset.mul_sum, mul_one]
      convert hsum0 using 1
      apply Finset.sum_congr rfl
      intro Q _
      rw [hram Q Q.2]
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) htmp
  have hpos (Q : p.primesOver S) : 1 ≤ Q.1.inertiaDeg R := Q.1.inertiaDeg_pos R
  have hcard : Fintype.card (p.primesOver S) ≤ 1 := calc
    Fintype.card (p.primesOver S) = ∑ _Q : p.primesOver S, (1 : ℕ) := by simp
    _ ≤ ∑ Q : p.primesOver S, Q.1.inertiaDeg R := Finset.sum_le_sum fun Q _ ↦ hpos Q
    _ = 1 := hsum
  haveI : Subsingleton (p.primesOver S) := Fintype.card_le_one_iff_subsingleton.mp hcard
  have huniq : p.primesOver S = {q} := by
    ext Q
    constructor
    · intro hQ
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (Subsingleton.elim (⟨Q,hQ⟩ : p.primesOver S) ⟨q,hq⟩))
    · rintro rfl
      exact hq
  have hqf : q.inertiaDeg R = 1 := by
    have hl : q.inertiaDeg R ≤ ∑ Q : p.primesOver S, Q.1.inertiaDeg R :=
      Finset.single_le_sum (f := fun Q : p.primesOver S ↦ Q.1.inertiaDeg R) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨q,hq⟩ : p.primesOver S))
    exact le_antisymm (hsum ▸ hl) (hpos ⟨q,hq⟩)
  haveI : IsLocalRing S := IsLocalRing.of_unique_max_ideal ⟨q, inferInstance, fun Q hQ ↦ by
    have hQR := Ideal.IsMaximal.under R Q
    have hQp : Q.under R = p := IsLocalRing.eq_maximalIdeal hQR
    haveI : Q.LiesOver p := ⟨hQp.symm⟩
    have hm : Q ∈ p.primesOver S := ⟨inferInstance,inferInstance⟩
    simpa [huniq] using hm⟩
  have hqmax : q = IsLocalRing.maximalIdeal S := IsLocalRing.eq_maximalIdeal inferInstance
  have hprincip := maximalIdeal_isPrincipal_of_isDedekindDomain S
  have hmem : ϑ ∈ q := by
    have h := (𝔮.intValuation_le_pow_iff_mem ϑ 1).mp (by rw [hval]; norm_num)
    simpa [q] using h
  have hnot : ϑ ∉ q ^ 2 := by
    intro h
    have h' := (𝔮.intValuation_le_pow_iff_mem ϑ 2).mpr h
    rw [hval, WithZero.exp_le_exp] at h'
    norm_num at h'
  have hne : ϑ ≠ 0 := by
    intro hz
    exact hnot (hz ▸ (q ^ 2).zero_mem)
  obtain ⟨j,hj⟩ := exists_maximalIdeal_pow_eq_of_principal S hprincip (Ideal.span {ϑ})
    (Ideal.span_singleton_eq_bot.not.mpr hne)
  rw [← hqmax] at hj
  have hqspan : q = Ideal.span {ϑ} := by
    rcases j with _|_ |j
    · rw [pow_zero] at hj
      have hle : Ideal.span {ϑ} ≤ q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have hh : (1:S) ∈ q := hle (by rw [hj]; simp)
      exact False.elim ((Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ hh isUnit_one))
    · simpa using hj.symm
    · have hh : ϑ ∈ q ^ (j + 2) := hj ▸ Ideal.subset_span (Set.mem_singleton ϑ)
      exact False.elim (hnot ((Ideal.pow_le_pow_right (by omega)) hh))
  have hmap : p.map (algebraMap R S) = q ^ n := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow hp]
    have hf : (p.primesOver S).toFinset = {q} := by
      ext Q
      simp [huniq]
    rw [hf, Finset.prod_singleton, hram q hq]
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  have hsurj : Function.Surjective (algebraMap (R ⧸ p) (S ⧸ q)) := by
    apply (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp _).surjective
    rwa [← Ideal.inertiaDeg_eq_of_isMaximal p q]
  have hexp (x : S) : ∃ a : R, ∃ y : S, x = algebraMap R S a + ϑ * y := by
    obtain ⟨a,ha⟩ := hsurj (Ideal.Quotient.mk q x)
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    have hea : Ideal.Quotient.mk q (algebraMap R S a) = Ideal.Quotient.mk q x := ha
    have hm : x - algebraMap R S a ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, hea, sub_self])
    rw [hqspan, Ideal.mem_span_singleton] at hm
    obtain ⟨y,hy⟩ := hm
    exact ⟨a,y,by rw [← hy]; ring⟩
  let A := Algebra.adjoin R ({ϑ} : Set S)
  have hθmem : ϑ ∈ A := Algebra.subset_adjoin (Set.mem_singleton ϑ)
  have happrox (m : ℕ) (x : S) : ∃ y ∈ A, x - y ∈ q ^ m := by
    induction m generalizing x with
    | zero => exact ⟨0, A.zero_mem, by simp⟩
    | succ m ih =>
      obtain ⟨a,z,hz⟩ := hexp x
      obtain ⟨y,hy,hyq⟩ := ih z
      refine ⟨algebraMap R S a + ϑ*y, A.add_mem (A.algebraMap_mem a) (A.mul_mem hθmem hy), ?_⟩
      rw [hz, show algebraMap R S a + ϑ * z - (algebraMap R S a + ϑ * y) = ϑ * (z-y) by ring,
        pow_succ']
      exact Ideal.mul_mem_mul hmem hyq
  apply top_unique
  change (⊤ : Submodule R S) ≤ A.toSubmodule
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := p) Module.Finite.fg_top
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  intro x _
  obtain ⟨y,hy,hyq⟩ := happrox n x
  rw [Ideal.smul_top_eq_map, hmap]
  exact Submodule.mem_sup.mpr ⟨y,hy,x-y,hyq,by ring⟩

theorem integralClosure_eq_adjoin_of_totallyRamified (𝔮 : HeightOneSpectrum S)
    [𝔮.asIdeal.LiesOver (IsLocalRing.maximalIdeal R)]
    (hram : ∀ 𝔮' ∈ (IsLocalRing.maximalIdeal R).primesOver S,
      𝔮'.ramificationIdx R = Module.finrank K L)
    {ϑ : L} (hint : IsIntegral R ϑ)
    (hval : 𝔮.valuation L ϑ = WithZero.exp (-1 : ℤ)) :
    integralClosure R L = Algebra.adjoin R ({ϑ} : Set L) := by
  let v := IsIntegralClosure.mk' S ϑ hint
  have hv : algebraMap S L v = ϑ := IsIntegralClosure.algebraMap_mk' _ _ _
  have hvval : 𝔮.intValuation v = WithZero.exp (-1 : ℤ) := by
    rw [← 𝔮.valuation_of_algebraMap (K := L) v]
    change 𝔮.valuation L (algebraMap S L v) = _
    rw [hv,hval]
  have hadj := adjoin_eq_top_of_totallyRamified (K := K) 𝔮 hram hvval
  have hm := congrArg (Subalgebra.map (IsScalarTower.toAlgHom R S L)) hadj
  rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top] at hm
  change Algebra.adjoin R {algebraMap S L v} = (IsScalarTower.toAlgHom R S L).range at hm
  rw [hv] at hm
  rw [hm]
  ext x
  exact IsIntegralClosure.isIntegral_iff (R := R) (A := S)

end Ideal
