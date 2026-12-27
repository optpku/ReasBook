/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import NumberFields_Keune_2023.Ch13.Lemma_13_18
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

/-- The units `(O_K / 𝔪₀)^*` of the residue ring modulo the finite part of the modulus `𝔪`. -/
abbrev finiteResidueUnits (𝔪 : Modulus K) : Type u := (𝓞 K ⧸ 𝔪.finitePart)ˣ

open scoped WithZero
open IsDedekindDomain

/-- Membership in the finite part, expressed by the required valuations at its prime divisors. -/
theorem mem_finitePart_iff_valuations (𝔪 : Modulus K) (a : 𝓞 K) :
    a ∈ 𝔪.finitePart ↔
      ∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
        p.intValuation a ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ)) := by
  classical
  obtain rfl | ha := eq_or_ne a 0
  · simp [zero_le]
  have haI : Ideal.span {a} ≠ (⊥ : Ideal (𝓞 K)) := mt Ideal.span_singleton_eq_bot.mp ha
  constructor
  · intro h p hp
    rw [p.intValuation_le_pow_iff_dvd]
    apply dvd_trans _ (Ideal.dvd_span_singleton.mpr h)
    let P := Associates.mk p.asIdeal
    have hP : Irreducible P := Associates.irreducible_mk.mpr p.irreducible
    apply Associates.mk_le_mk_iff_dvd.mp
    rw [Associates.mk_pow]
    exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr 𝔪.finitePart_ne_bot) hP).mpr le_rfl
  · intro h
    apply Ideal.dvd_span_singleton.mp
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le 𝔪.finitePart_ne_bot]
    intro q hq
    let p : HeightOneSpectrum (𝓞 K) := ⟨q, Ideal.isPrime_of_prime hq, hq.ne_zero⟩
    let n := 𝔪.finiteExponent p
    have hpow (j : ℕ) : p.asIdeal ^ j ∣ 𝔪.finitePart ↔ j ≤ n := by
      rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
      exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr 𝔪.finitePart_ne_bot)
        (Associates.irreducible_mk.mpr p.irreducible)
    change emultiplicity p.asIdeal 𝔪.finitePart ≤ emultiplicity p.asIdeal (Ideal.span {a})
    rw [emultiplicity_eq_of_dvd_of_not_dvd ((hpow n).mpr le_rfl)
      (fun ht ↦ Nat.not_succ_le_self n ((hpow (n + 1)).mp ht)), ← pow_dvd_iff_le_emultiplicity]
    obtain hn | hn := Nat.eq_zero_or_pos n
    · simp [hn]
    · exact (p.intValuation_le_pow_iff_dvd a n).mp (h p hn)

private theorem valuation_eq_one_of_primeTo (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup)
    (p : HeightOneSpectrum (𝓞 K)) (hp : 0 < 𝔪.finiteExponent p) :
    p.valuation K (α.1 : K) = 1 := by
  have h := α.2 p hp
  rw [valuation_toPrincipalIdeal p α.1, h, neg_zero, WithZero.exp_zero]

/-- A field unit prime to the modulus admits an integral numerator with a denominator
that is one modulo the finite ideal. -/
theorem exists_integralNumerator (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup) :
    ∃ a b : 𝓞 K, (α.1 : K) * (b : K) = (a : K) ∧ Ideal.Quotient.mk 𝔪.finitePart b = 1 := by
  let D : Ideal (𝓞 K) :=
    { carrier := {b | (α.1 : K) * (b : K) ∈ (algebraMap (𝓞 K) K).range}
      zero_mem' := by simp
      add_mem' := by
        rintro b c ⟨u, hu⟩ ⟨v, hv⟩
        refine ⟨u + v, ?_⟩
        simpa [mul_add, hu, hv]
      smul_mem' := by
        rintro c b ⟨u, hu⟩
        refine ⟨c * u, ?_⟩
        change algebraMap (𝓞 K) K (c * u) = (α.1 : K) * (algebraMap (𝓞 K) K (c * b))
        rw [map_mul, map_mul, hu]
        ring }
  have hD : IsCoprime D 𝔪.finitePart := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra ht
    obtain ⟨q,hq,hle⟩ := Ideal.exists_le_maximal _ ht
    let p : HeightOneSpectrum (𝓞 K) :=
      ⟨q, hq.isPrime, fun h ↦ 𝔪.finitePart_ne_bot (eq_bot_iff.mpr
        ((le_sup_right.trans hle).trans_eq h))⟩
    have hprime : 0 < 𝔪.finiteExponent p := by
      apply Nat.pos_of_ne_zero
      exact (Associates.count_ne_zero_iff_dvd 𝔪.finitePart_ne_bot p.irreducible).mpr
        (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))
    have hv := (valuation_eq_one_of_primeTo 𝔪 α p hprime).le
    obtain ⟨a,b,hab⟩ := p.exists_primeCompl_mul_eq_of_integer (α.1 : K) hv
    have hb : b.1 ∈ D := ⟨a, hab.symm⟩
    exact b.2 (hle ((le_sup_left : D ≤ D ⊔ 𝔪.finitePart) hb))
  obtain ⟨b,hb,c,hc,hbc⟩ := Ideal.isCoprime_iff_exists.mp hD
  obtain ⟨a,ha⟩ := hb
  refine ⟨a,b,ha.symm,?_⟩
  apply_fun Ideal.Quotient.mk 𝔪.finitePart at hbc
  rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hc, add_zero, map_one] at hbc

noncomputable def integralNumerator (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup) : 𝓞 K :=
  Classical.choose (exists_integralNumerator 𝔪 α)

private theorem integralNumerator_spec (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup) :
    ∃ b : 𝓞 K, (α.1 : K) * (b : K) = (integralNumerator 𝔪 α : K) ∧
      Ideal.Quotient.mk 𝔪.finitePart b = 1 :=
  Classical.choose_spec (exists_integralNumerator 𝔪 α)

/-- The residue of an integral numerator does not depend on the choice of denominator
that is one modulo the ideal. -/
theorem integralNumerator_mod_eq (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup) (a b : 𝓞 K)
    (hab : (α.1 : K) * (b : K) = (a : K))
    (hb : Ideal.Quotient.mk 𝔪.finitePart b = 1) :
    Ideal.Quotient.mk 𝔪.finitePart (integralNumerator 𝔪 α) =
      Ideal.Quotient.mk 𝔪.finitePart a := by
  obtain ⟨d,hd,hd'⟩ := integralNumerator_spec 𝔪 α
  have h : integralNumerator 𝔪 α * b = a * d := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul]
    calc
      _ = ((α.1 : K) * (d : K)) * (b : K) := congrArg (fun x : K ↦ x * (b : K)) hd.symm
      _ = ((α.1 : K) * (b : K)) * (d : K) := by ring
      _ = _ := congrArg (fun x : K ↦ x * (d : K)) hab
  apply_fun Ideal.Quotient.mk 𝔪.finitePart at h
  simpa only [map_mul, hb, hd', mul_one] using h

/-- Multiplication of integral representatives in the residue ring. -/
theorem integralNumerator_mul (𝔪 : Modulus K) (α β : 𝔪.primeToSubgroup) :
    Ideal.Quotient.mk 𝔪.finitePart (integralNumerator 𝔪 (α * β)) =
      Ideal.Quotient.mk 𝔪.finitePart (integralNumerator 𝔪 α) *
        Ideal.Quotient.mk 𝔪.finitePart (integralNumerator 𝔪 β) := by
  obtain ⟨b,hb,hb'⟩ := integralNumerator_spec 𝔪 α
  obtain ⟨d,hd,hd'⟩ := integralNumerator_spec 𝔪 β
  rw [← map_mul]
  refine integralNumerator_mod_eq 𝔪 (α * β) _ (b * d) ?_ (by simp [hb', hd'])
  change (α.1 : K) * (β.1 : K) * ((b * d : 𝓞 K) : K) = _
  change (α.1 : K) * (β.1 : K) * algebraMap (𝓞 K) K (b * d) =
    algebraMap (𝓞 K) K (integralNumerator 𝔪 α * integralNumerator 𝔪 β)
  rw [map_mul, map_mul]
  calc
    _ = ((α.1 : K) * (b : K)) * ((β.1 : K) * (d : K)) := by ring
    _ = _ := congrArg₂ (· * ·) hb hd

/-- Reduction on units represented by fractions with denominator one modulo the ideal. -/
noncomputable def primeToResidueUnits (𝔪 : Modulus K) : 𝔪.primeToSubgroup →* 𝔪.finiteResidueUnits :=
  MonoidHom.toHomUnits
    { toFun := fun α ↦ Ideal.Quotient.mk 𝔪.finitePart (integralNumerator 𝔪 α)
      map_one' := (integralNumerator_mod_eq 𝔪 1 1 1 (by simp) (map_one _)).trans (map_one _)
      map_mul' := integralNumerator_mul 𝔪 }

theorem coe_primeToResidueUnits (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup) :
    ((primeToResidueUnits 𝔪 α : 𝔪.finiteResidueUnits) : 𝓞 K ⧸ 𝔪.finitePart) =
      Ideal.Quotient.mk 𝔪.finitePart (integralNumerator 𝔪 α) := rfl

theorem primeToResidueUnits_apply (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup) (a b : 𝓞 K)
    (hab : (α.1 : K) * (b : K) = (a : K)) (hb : Ideal.Quotient.mk 𝔪.finitePart b = 1) :
    (primeToResidueUnits 𝔪 α : 𝓞 K ⧸ 𝔪.finitePart) = Ideal.Quotient.mk 𝔪.finitePart a :=
  integralNumerator_mod_eq 𝔪 α a b hab hb

/-- The kernel of the reduction is exactly the finite congruence subgroup. -/
theorem primeToResidueUnits_eq_one_iff (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup) :
    primeToResidueUnits 𝔪 α = 1 ↔ α.1 ∈ 𝔪.oneModSubgroupFinitePart := by
  obtain ⟨b,hb,hb'⟩ := integralNumerator_spec 𝔪 α
  let a := integralNumerator 𝔪 α
  have hq : Ideal.Quotient.mk 𝔪.finitePart (a - b) = 0 ↔ primeToResidueUnits 𝔪 α = 1 := by
    rw [map_sub, hb', sub_eq_zero, ← coe_primeToResidueUnits]
    exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
  rw [← hq, Ideal.Quotient.eq_zero_iff_mem, mem_finitePart_iff_valuations,
    mem_oneModSubgroupFinitePart]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  have hbm : b - 1 ∈ 𝔪.finitePart :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hb', map_one, sub_self])
  have hsmall : WithZero.exp (-(𝔪.finiteExponent p : ℤ)) < (1 : ℤᵐ⁰) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hv := ((mem_finitePart_iff_valuations 𝔪 (b - 1)).mp hbm p hp).trans_lt hsmall
  have hvb := p.intValuation.map_eq_of_sub_lt (hv.trans_eq (map_one _).symm)
  rw [map_one] at hvb
  rw [← p.valuation_of_algebraMap (K := K)]
  change p.valuation K (algebraMap (𝓞 K) K (a - b)) ≤ _ ↔ _
  have hdiff : algebraMap (𝓞 K) K (a - b) = ((α.1 : K) - 1) * (b : K) := by
    rw [map_sub]
    change (integralNumerator 𝔪 α : K) - (b : K) = _
    rw [← hb]
    ring
  rw [hdiff, map_mul]
  have hval : p.valuation K (b : K) = 1 :=
    (p.valuation_of_algebraMap (K := K) b).trans hvb
  rw [hval, mul_one]

/-- Reduction is onto the units in the residue ring. -/
theorem primeToResidueUnits_surjective (𝔪 : Modulus K) :
    Function.Surjective (primeToResidueUnits 𝔪) := by
  intro u
  by_cases hi : 𝔪.finitePart = ⊤
  · haveI : Subsingleton (𝓞 K ⧸ 𝔪.finitePart) := by
      rw [hi]
      infer_instance
    exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
  haveI : Nontrivial (𝓞 K ⧸ 𝔪.finitePart) := Ideal.Quotient.nontrivial_iff.mpr hi
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ 𝔪.finitePart)
  have ha0 : a ≠ 0 := fun h ↦ u.ne_zero (by simpa [h] using ha.symm)
  let α := Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha0)
  have hα : α ∈ 𝔪.primeToSubgroup := by
    intro p hp
    have hpi : 𝔪.finitePart ≤ p.asIdeal := Ideal.le_of_dvd
      ((Associates.count_ne_zero_iff_dvd 𝔪.finitePart_ne_bot p.irreducible).mp (Nat.ne_of_gt hp))
    letI : p.asIdeal.IsMaximal := p.isMaximal
    have ham : a ∉ p.asIdeal := by
      intro h
      let f := Ideal.Quotient.factor hpi
      have hu : IsUnit (f (Ideal.Quotient.mk 𝔪.finitePart a)) := by
        rw [ha]
        exact u.isUnit.map f
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr h] at hu
      exact not_isUnit_zero hu
    have hv : p.valuation K (α : K) = 1 :=
      (p.valuation_of_algebraMap (K := K) a).trans
        ((p.intValuation_eq_one_iff_mem_primeCompl a).mpr ham)
    rw [valuation_toPrincipalIdeal, ← WithZero.exp_zero, WithZero.exp_inj] at hv
    omega
  refine ⟨⟨α,hα⟩,Units.ext ?_⟩
  exact (primeToResidueUnits_apply 𝔪 ⟨α,hα⟩ a 1 (by simp [α]) (map_one _)).trans ha

theorem oneModSubgroup_subgroupOf_le_ker_primeToResidueUnits (𝔪 : Modulus K) :
    𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup ≤ MonoidHom.ker (primeToResidueUnits 𝔪) :=
  fun α h ↦ (primeToResidueUnits_eq_one_iff 𝔪 α).mpr
    ((mem_oneModSubgroupFinitePart 𝔪).mpr h.1)

def residueClassGroupToFiniteResidueUnits (𝔪 : Modulus K) :
    𝔪.residueClassGroup →* 𝔪.finiteResidueUnits :=
  QuotientGroup.lift (𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup)
    (primeToResidueUnits 𝔪) (oneModSubgroup_subgroupOf_le_ker_primeToResidueUnits 𝔪)

theorem residueClassGroupToFiniteResidueUnits_mk (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup) :
    residueClassGroupToFiniteResidueUnits 𝔪 (residueClassGroup.mk 𝔪 α) =
      primeToResidueUnits 𝔪 α := rfl

end Modulus

end NumberField
