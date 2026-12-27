/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_76_NormContinuity
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFLocal
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma avoid (w : Modulus K) (p : HeightOneSpectrum (𝓞 K)) :
    ∃ d : Modulus K, ¬ p.asIdeal ∣ d.finitePart ∧
      ∀ a ∈ d.oneModSubgroup, p.normalizedPrincipalIdeal K a ∈ w.coprimeSubgroup := by
  obtain ⟨J,hj,h⟩ := (FiniteMultiplicity.of_prime_left p.prime
    w.finitePart_ne_bot).exists_eq_pow_mul_and_not_dvd
  have hn : J ≠ ⊥ := by
    intro he
    rw [he,Ideal.mul_bot] at hj
    exact w.finitePart_ne_bot hj
  let d := ofIdeal J hn
  refine ⟨d,h,fun a ha q hq => ?_⟩
  rw [← remove,outside_count]
  split_ifs with hqp
  · rfl
  apply oneModSubgroup_le_primeToSubgroup d ha
  apply (finiteExponent_pos_iff_dvd d q).mpr
  have hd := (finiteExponent_pos_iff_dvd w q).mp hq
  rw [hj] at hd
  rcases q.prime.dvd_or_dvd hd with hp|hp
  · have hh := q.prime.dvd_of_dvd_pow hp
    exact (hqp (Finset.mem_singleton.mpr (HeightOneSpectrum.ext
      (p.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.dvd_iff_le.mp hh)).symm))).elim
  · exact hp

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma norm_delete {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor n p) (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    (a : Lˣ) (ha : q.normalizedPrincipalIdeal L a ∈ (n.induce L).coprimeSubgroup) :
    relNorm K L (q.normalizedPrincipalIdeal L a) =
      p.normalizedPrincipalIdeal K (Units.map (Algebra.norm K) a) := by
  letI := q.isMaximal
  letI := p.isMaximal
  have he : relNorm K L (HeightOneSpectrum.primeIdealUnit L q) =
      HeightOneSpectrum.primeIdealUnit K p ^ q.asIdeal.inertiaDeg (𝓞 K) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,HeightOneSpectrum.coe_primeIdealUnit]
    refine (relNorm_coeIdeal K L q.asIdeal q.ne_bot).trans ?_
    rw [Ideal.relNorm_eq_pow_of_isMaximal q.asIdeal p.asIdeal,FractionalIdeal.coeIdeal_pow]
  have hz : outside {p} (HeightOneSpectrum.primeIdealUnit K p) = 1 := by
    apply (FractionalIdeal.countEquiv K).injective
    apply Multiplicative.toAdd.injective
    ext t
    rw [FractionalIdeal.countEquiv_apply,outside_count,map_one]
    change (if t ∉ ({p} : Finset _) then
      FractionalIdeal.count K t (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) else 0) = 0
    rw [FractionalIdeal.count_maximal]
    by_cases h : p = t
    · subst t; simp
    · simp [h,Ne.symm h]
  have hc := relNorm_mem_coprimeSubgroup n ha
  rw [← outside_fixed {p} _ (fun t ht => hc t (by
    rw [Finset.mem_singleton.mp ht]
    exact (finiteExponent_pos_iff_dvd n p).mpr P.prime_dvd))]
  rw [← remove p,HeightOneSpectrum.normalizedPrincipalIdeal,map_mul,relNorm_toPrincipalIdeal,
    map_zpow,he,map_mul,map_zpow,map_pow,hz,one_pow,one_zpow,mul_one]

set_option maxHeartbeats 1800000 in
lemma shifted {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}
    [IsAbelianGalois K L] (P : PrimePowerCofactor n p)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : n.IsArtinMapFor L φ)
    (a : P.fullCofactor.oneModSubgroup) :
    shiftedArtin P.fullCofactor (some p) φ a = (full K L (p.normalizedPrincipalIdeal K a.val))⁻¹ := by
  have hi : p.normalizedPrincipalIdeal K a.val ∈ n.coprimeSubgroup := by
    rw [← remove]
    exact cleared P (oneModSubgroup_le_primeToSubgroup _ a.property)
  exact congrArg Inv.inv (agree n φ hφ ⟨_,hi⟩).symm

end NumberField.NFLocal
