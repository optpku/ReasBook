/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Notation_13_110
public import NumberFields_Keune_2023.Ch13.Lemma_13_118
public import NumberFields_Keune_2023.Ch13.Theorem_13_101_Density
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors Topology
open scoped IsMulCommutative
open IsDedekindDomain Filter
namespace NumberField.NFImage
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]
open ArtinAtModulus

set_option maxHeartbeats 1400000 in
lemma field_bound {F : Type u} [Field F] [Finite F] {n : ℕ} (hn : 1 < n)
    (h : ∀ x : F, x ^ n = x) : Nat.card F ≤ n := by
  letI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  have hd : Fintype.card F - 1 ∣ n - 1 := by
    apply (FiniteField.forall_pow_eq_one_iff (K := F) _).mp
    intro x
    apply mul_right_cancel (b := x)
    rw [one_mul,← pow_succ, Nat.sub_add_cancel hn.le]
    exact Units.ext (by simpa using h x.val)
  have := Nat.le_of_dvd (by omega : 0 < n - 1) hd
  omega

set_option maxHeartbeats 1400000 in
lemma residue (p : Ideal (𝓞 K)) [p.IsMaximal] (r : Ideal (𝓞 L)) [r.IsMaximal]
    [r.LiesOver p] (h : ∀ x : 𝓞 L, x - x ^ Ideal.absNorm p ∈ r) :
    r.inertiaDeg (𝓞 K) = 1 := by
  letI : Field (𝓞 L ⧸ r) := Ideal.Quotient.field r
  letI : Finite (𝓞 L ⧸ r) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne r)
  have hp : 1 < Ideal.absNorm p := by
    have h0 := (Ideal.absNorm_ne_zero_iff p).mpr
      (Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne p))
    have h1 : Ideal.absNorm p ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp Ideal.IsPrime.ne_top'
    omega
  have he : Ideal.absNorm r ≤ Ideal.absNorm p := by
    apply field_bound (F := 𝓞 L ⧸ r) hp
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have ht := (Ideal.Quotient.eq_zero_iff_mem (I := r)).mpr (h x)
    rw [map_sub,map_pow,sub_eq_zero] at ht
    exact ht.symm
  rw [← Ideal.absNorm_pow_inertiaDeg p r] at he
  exact le_antisymm ((pow_le_pow_iff_right₀ hp).mp (by rwa [pow_one]))
    (Ideal.inertiaDeg_pos r (𝓞 K))

variable [IsAbelianGalois K L]
set_option maxHeartbeats 1400000 in
lemma frob_mem (Φ : GeneralizedArtinMap K L) (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (p : HeightOneSpectrum (𝓞 K)) (hn : ¬p.asIdeal ∣ m.finitePart)
    (q : Ideal.primesOver p.asIdeal (𝓞 L)) [Finite (𝓞 L ⧸ q.1)] :
    arithFrobAt (𝓞 K) Gal(L/K) q.1 ∈ (restrictedArtinMap Φ m hm).range := by
  have hp := of_not_not (mt (hm p) hn)
  have ha : HeightOneSpectrum.primeIdealUnit K p ∈ m.coprimeSubgroup := by
    intro v hv
    change FractionalIdeal.count K v (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) = 0
    apply FractionalIdeal.count_maximal_coprime K v
    rintro rfl
    exact hn ((Modulus.finiteExponent_pos_iff_dvd _ _).mp hv)
  exact ⟨⟨_,ha⟩, abelianIdealArtinMap_apply_prime Φ p hp q⟩

set_option maxHeartbeats 1400000 in
lemma split_fixed (Φ : GeneralizedArtinMap K L) (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (E : IntermediateField K L) (he : ∀ x : E, ∀ σ ∈ (restrictedArtinMap Φ m hm).range,
      σ (x : L) = x)
    (p : HeightOneSpectrum (𝓞 K)) (hn : ¬p.asIdeal ∣ m.finitePart)
    (r : Ideal (𝓞 E)) [r.IsPrime] [hr : r.LiesOver p.asIdeal] :
    r.ramificationIdx (𝓞 K) = 1 ∧ r.inertiaDeg (𝓞 K) = 1 := by
  letI : Module.Finite (𝓞 K) (𝓞 E) := IsIntegralClosure.finite (𝓞 K) K E (𝓞 E)
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  have hp := of_not_not (mt (hm p) hn)
  refine ⟨(isUnramifiedIn_intermediateField_of_isUnramifiedIn E p hp).ramificationIdx_eq_one hr,?_⟩
  letI : r.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal r p.asIdeal
  obtain ⟨⟨q,hq,hqr⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) r
  letI : q.IsPrime := hq
  letI : q.LiesOver r := hqr
  letI : q.LiesOver p.asIdeal := Ideal.LiesOver.trans q r p.asIdeal
  letI : Finite (𝓞 L ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q)
  let σ := arithFrobAt (𝓞 K) Gal(L/K) q
  have hs : σ ∈ (restrictedArtinMap Φ m hm).range :=
    frob_mem Φ m hm p hn ⟨q,hq,inferInstance⟩
  have hf : IsArithFrobAt (𝓞 K) σ q := IsArithFrobAt.arithFrobAt _ _ _
  apply residue p.asIdeal r
  intro x
  have hx : σ • algebraMap (𝓞 E) (𝓞 L) x = algebraMap (𝓞 E) (𝓞 L) x := by
    apply RingOfIntegers.coe_injective
    exact he (x : E) σ hs
  have hu : p.asIdeal = q.under (𝓞 K) := Ideal.LiesOver.over
  rw [hqr.over, hu]
  change algebraMap (𝓞 E) (𝓞 L) (x - x ^ Nat.card (𝓞 K ⧸ q.under (𝓞 K))) ∈ q
  rw [map_sub,map_pow,← hx]
  simpa only [hx] using (show σ • algebraMap (𝓞 E) (𝓞 L) x -
    (algebraMap (𝓞 E) (𝓞 L) x) ^ Nat.card (𝓞 K ⧸ q.under (𝓞 K)) ∈ q from hf _)

end NumberField.NFImage
