/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Representatives
public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Descent
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal
namespace NumberField.NFHasse
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]

def ord (p : HeightOneSpectrum (𝓞 K)) : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (count K p (toPrincipalIdeal (𝓞 K) K x))
  map_one' := by simp [count_one]
  map_mul' := by
    intro x y
    rw [map_mul,Units.val_mul,count_mul K p (Units.ne_zero _) (Units.ne_zero _)]
    rfl

set_option maxHeartbeats 1900000 in
open scoped Classical in
lemma unit_criterion (s : Finset (HeightOneSpectrum (𝓞 K))) (a : Kˣ) :
    a ∈ (divisor s).ker ↔ ∀ p ∉ s, ord p a = 1 := by
  change outside s (toPrincipalIdeal (𝓞 K) K a) = 1 ↔ _
  rw [discarded]
  constructor
  · intro h p hp
    by_contra hh
    exact hp (h (Finsupp.mem_support_iff.mpr (fun e => hh (congrArg Multiplicative.ofAdd e))))
  · intro h p hp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hp) (congrArg Multiplicative.toAdd (h p hn))

variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
set_option maxHeartbeats 1900000 in
lemma ramified_support (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)), ∀ p : HeightOneSpectrum (𝓞 K),
      ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal → p ∈ s := by
  classical
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  let d := differentIdeal (𝓞 K) (𝓞 L)
  have hd : d ≠ ⊥ := differentIdeal_ne_bot
  let J := d.comap (algebraMap (𝓞 K) (𝓞 L))
  have hJ : J ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot _ hd
  let m := Modulus.ofIdeal J hJ
  refine ⟨(exponentSupport_finite m).toFinset,?_⟩
  intro p hp
  rw [Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain] at hp
  push Not at hp
  obtain ⟨q,hq,hqp,hqu⟩ := hp
  letI : q.IsMaximal := hq
  letI : q.LiesOver p.asIdeal := hqp
  have hqd : q ∣ d := (dvd_differentIdeal_iff).2 hqu
  apply (Set.Finite.mem_toFinset _).mpr
  apply (finiteExponent_pos_iff_dvd m p).mpr
  change p.asIdeal ∣ J
  rw [Ideal.dvd_iff_le]
  have hle := Ideal.comap_mono (f := algebraMap (𝓞 K) (𝓞 L)) (Ideal.dvd_iff_le.mp hqd)
  exact hle.trans_eq (q.over_def p.asIdeal).symm

set_option maxHeartbeats 1900000 in
lemma moved (g : Gal(L/K)) (x : Lˣ) :
    g • toPrincipalIdeal (𝓞 L) L x =
      toPrincipalIdeal (𝓞 L) L (Units.map g.toMonoidHom x) := by
  let e := MulSemiringAction.toRingEquiv Gal(L/K) (𝓞 L) g
  let f := IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) e
  have hf : f.toRingHom = g.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 L)
    intro y
    change IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) e (algebraMap (𝓞 L) L y) = g _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  apply Units.ext
  change ringEquivOfRingEquiv L L e ((toPrincipalIdeal (𝓞 L) L x).val) = _
  rw [coe_toPrincipalIdeal,coe_toPrincipalIdeal]
  change ringEquivOfRingEquiv L L e (spanSingleton (𝓞 L)⁰ (x:L)) =
    spanSingleton (𝓞 L)⁰ (g (x:L))
  rw [ringEquivOfRingEquiv_spanSingleton]
  exact congrArg (spanSingleton (𝓞 L)⁰) (DFunLike.congr_fun hf (x:L))

lemma ord_move (g : Gal(L/K)) (q : HeightOneSpectrum (𝓞 L)) (x : Lˣ) :
    ord (g • q) (Units.map g.toMonoidHom x) = ord q x := by
  apply Multiplicative.toAdd.injective
  change count L (g • q) (toPrincipalIdeal (𝓞 L) L (Units.map g.toMonoidHom x)) = _
  rw [← moved,NFSup.act_count]
  rfl

set_option maxHeartbeats 1900000 in
lemma ord_base (q : HeightOneSpectrum (𝓞 L)) (x : Kˣ) :
    ord q (Units.map (algebraMap K L) x) =
      (ord (under (𝓞 K) q) x) ^ q.asIdeal.ramificationIdx (𝓞 K) := by
  have h := NFSup.extension_count q (toPrincipalIdeal (𝓞 K) K x)
  rw [coe_toPrincipalIdeal] at h
  change count L q (extendedHom L (𝓞 L) (spanSingleton (𝓞 K)⁰ (x:K))) = _ at h
  have he : IsFractionRing.map (K := K) (L := L)
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) = algebraMap K L := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    intro a
    rw [show (IsFractionRing.map (K := K) (L := L) (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)))
      (algebraMap (𝓞 K) K a) = algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a) from IsLocalization.map_eq _ _]
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  rw [extendedHom_spanSingleton,he] at h
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul]
  change count L q (toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap K L) x)) = _
  rw [coe_toPrincipalIdeal]
  change _ = _ * count K (under (𝓞 K) q) (toPrincipalIdeal (𝓞 K) K x)
  rw [coe_toPrincipalIdeal]
  exact h
end NumberField.NFHasse
