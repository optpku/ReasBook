/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.AlgebraInstances
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import NumberFields_Keune_2023.Ch10.Theorem_10_101

/-! # Theorem 10.40 · Keune, *Number Fields* -/

@[expose] public section

open scoped Valued WithZero

namespace Valued

open IsLocalRing IsDedekindDomain
open scoped Topology

noncomputable section

theorem integralClosure_dvr_and_complete_extension
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] [Valued F ℤᵐ⁰] [CompleteSpace F]
    [(Valued.v : Valuation F ℤᵐ⁰).IsRankOneDiscrete] :
    IsDiscreteValuationRing (integralClosure 𝒪[F] E) ∧
      ∃ w : Valued E ℤᵐ⁰, letI := w
        CompleteSpace E ∧ w.v.IsRankOneDiscrete ∧
          (w.v.valuationSubring : Set E) = (integralClosure 𝒪[F] E : Set E) := by
  classical
  let R := ↥𝒪[F]
  let S := ↥(integralClosure R E)
  let v : Valuation F ℤᵐ⁰ := Valued.v
  letI : v.IsRankOneDiscrete := ‹(Valued.v : Valuation F ℤᵐ⁰).IsRankOneDiscrete›
  letI : IsDiscreteValuationRing R := Valuation.valuationSubring_isDiscreteValuationRing v
  letI : IsDedekindDomain S := integralClosure.isDedekindDomain R F E
  letI : IsFractionRing S E := IsIntegralClosure.isFractionRing_of_finite_extension R F E S
  letI : Module.Finite R S := IsIntegralClosure.finite R F E S
  let π : HeightOneSpectrum R := ⟨IsLocalRing.maximalIdeal R,inferInstance,IsDiscreteValuationRing.not_a_field R⟩
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (IsLocalRing.maximalIdeal R) (S:=S)
  letI : q.IsMaximal := hq
  have hq0 : q ≠ ⊥ := by
    have hle : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ≤ q :=
      Ideal.map_le_iff_le_comap.mpr (Ideal.over_def q (IsLocalRing.maximalIdeal R)).le
    intro hqzero
    rw [hqzero, le_bot_iff] at hle
    exact (Ideal.map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field R)) hle
  let ρ : HeightOneSpectrum S := ⟨q,inferInstance,hq0⟩
  letI : ρ.asIdeal.LiesOver π.asIdeal := hqp
  have hpEquiv : (π.valuation F).IsEquiv v := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    constructor
    · intro hx
      obtain ⟨a,b,hb⟩ := π.exists_primeCompl_mul_eq_of_integer x hx
      have hbunit : IsUnit (b.val : R) := (IsLocalRing.notMem_maximalIdeal).1 b.property
      have hvb : v (algebraMap R F b.val) = 1 :=
        (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers v)).mp hbunit
      have hval := congrArg v hb
      rw [map_mul,hvb,mul_one] at hval
      rw [hval]
      exact (Valuation.integer.integers v).map_le_one a
    · intro hx
      obtain ⟨a,rfl⟩ := (Valuation.integer.integers v).exists_of_le_one hx
      exact π.valuation_le_one a
  let w : Valued E ℤᵐ⁰ := Valued.mk' (ρ.valuation E)
  letI := w
  have hwdiscrete : w.v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' (ρ.valuation E)
  letI := hwdiscrete
  have hext : v.HasExtension w.v := by
    constructor
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    change v x ≤ 1 ↔ ρ.valuation E (algebraMap F E x) ≤ 1
    have hEqx : π.valuation F x ≤ 1 ↔ v x ≤ 1 := Valuation.isEquiv_iff_val_le_one.mp hpEquiv
    rw [← hEqx, ← π.valuation_liesOver E ρ]
    exact (pow_le_one_iff_of_nonneg zero_le
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver ρ.asIdeal π.ne_bot)).symm
  letI := hext
  have hwcont : Continuous (algebraMap F E) := by
    have h1 : UniformContinuous (WithVal.equiv (π.valuation F)).symm :=
      Valuation.IsEquiv.uniformContinuous_equiv_symm rfl hpEquiv.symm
    have h2 := HeightOneSpectrum.uniformContinuous_algebraMap_liesOver F E π ρ
    have h3 : UniformContinuous (WithVal.equiv (ρ.valuation E)) :=
      Valuation.IsEquiv.uniformContinuous_equiv rfl Valuation.IsEquiv.refl
    exact (h3.comp (h2.comp h1)).continuous
  letI : ContinuousSMul F E := ⟨(continuous_algebraMap_iff_smul F E).mp hwcont⟩
  letI : (Valued.v : Valuation F ℤᵐ⁰).RankOne := Valuation.IsRankOneDiscrete.rankOne _ (show 1 < (2 : NNReal) by norm_num)
  letI : NontriviallyNormedField F := Valued.toNontriviallyNormedField F ℤᵐ⁰
  have hcomplete : CompleteSpace E := FiniteDimensional.complete F E
  letI := hcomplete
  let V := ↥𝒪[E]
  let rmap : S →+* V := (algebraMap S E).codRestrict (𝒪[E]) (fun x => ρ.valuation_le_one x)
  let f := (IsLocalRing.residue V).comp rmap
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : ρ.valuation E (a : E) ≤ 1 := a.property
    obtain ⟨r,hr⟩ := ρ.exists_valuation_sub_lt_of_integer ha 1
    refine ⟨r,?_⟩
    apply Ideal.Quotient.eq.mpr
    apply (Valuation.mem_maximalIdeal_iff E w.v).mpr
    change ρ.valuation E (algebraMap S E r - (a : E)) < 1
    simpa using hr
  have hker : RingHom.ker f = q := by
    ext a
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) (rmap a) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hmem : rmap a ∈ IsLocalRing.maximalIdeal V ↔ w.v (rmap a : E) < 1 :=
      Valuation.mem_maximalIdeal_iff E w.v
    rw [hmem]
    change ρ.valuation E (algebraMap S E a) < 1 ↔ _
    exact ρ.valuation_lt_one_iff_mem (K := E) a
  let j : S ⧸ q ≃+* 𝓀[E] :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  let i : R ⧸ IsLocalRing.maximalIdeal R ≃+* 𝓀[F] := RingEquiv.refl _
  have hc : (algebraMap 𝓀[F] 𝓀[E]).comp i.toRingHom =
      j.toRingHom.comp (algebraMap (R ⧸ IsLocalRing.maximalIdeal R) (S ⧸ q)) := by
    apply RingHom.ext
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    change algebraMap 𝓀[F] 𝓀[E] (IsLocalRing.residue R r) =
      j (Ideal.Quotient.mk q (algebraMap R S r))
    change IsLocalRing.residue V (algebraMap R V r) = j (Ideal.Quotient.mk q (algebraMap R S r))
    simp only [j,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk,
      RingHom.comp_apply,f]
    congr 1
  have hd : Module.finrank 𝓀[F] 𝓀[E] = (IsLocalRing.maximalIdeal R).inertiaDeg' q :=
    (Algebra.finrank_eq_of_equiv_equiv i j hc).symm.trans (Ideal.inertiaDeg'_algebraMap _ _).symm
  have hfinite : Module.Finite 𝓀[F] 𝓀[E] := Module.finite_of_finrank_pos (by
    rw [hd]; exact Ideal.inertiaDeg'_pos _ _)
  letI : Module.Finite R V := Valuation.finite_integer_of_finite_residueField hfinite
  have hset : (w.v.valuationSubring : Set E) = (integralClosure R E : Set E) := by
    ext x
    constructor
    · intro hx
      let y : V := ⟨x,hx⟩
      have hy : IsIntegral R y := Algebra.IsIntegral.isIntegral y
      exact hy.map (IsScalarTower.toAlgHom R V E)
    · intro hx
      exact ρ.valuation_le_one (⟨x,hx⟩ : S)
  have hinj : Function.Injective rmap := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : V => (z : E)) h
  let e : S ≃+* V := RingEquiv.ofBijective rmap ⟨hinj,by
    intro x
    have hx : (x : E) ∈ (integralClosure R E : Set E) := by
      rw [← hset]; exact x.property
    refine ⟨⟨x,hx⟩,Subtype.ext rfl⟩⟩
  letI : IsDiscreteValuationRing V := Valuation.valuationSubring_isDiscreteValuationRing w.v
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm, w,hcomplete,hwdiscrete,hset⟩

end

end Valued
