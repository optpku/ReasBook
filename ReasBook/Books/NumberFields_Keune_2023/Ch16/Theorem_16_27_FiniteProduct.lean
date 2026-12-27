/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_27_FinitePlace
public import NumberFields_Keune_2023.Ch13.Lemma_13_18

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise WithZero
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFResidue
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFIndex NFExist
open InfinitePlace MulAction
variable [FiniteDimensional K L] [IsAbelianGalois K L]

lemma primary_val (m : Modulus K) (p : HeightOneSpectrum (𝓞 K))
    (h : 0 < m.finiteExponent p) (a : Kˣ) (ha : a ∈ primary m p) :
    p.valuation K ((a:K) - 1) ≤ WithZero.exp (-(m.finiteExponent p : ℤ)) := by
  unfold primary at ha
  rw [global_iff p _ _ h,principal p _ h] at ha
  have hx : Valued.v (algebraMap K (p.adicCompletion K) ((a:K)-1)) =
      p.valuation K ((a:K)-1) := p.valuedAdicCompletion_eq_valuation' _
  rw [← hx,map_sub,map_one]
  exact ha

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma normalize_outside {m : Modulus K} {s : Finset (HeightOneSpectrum (𝓞 K))}
    (hs : ∀ p, 0 < m.finiteExponent p ↔ p ∈ s) {p : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor m p) (b : Kˣ) (hb : b ∈ P.fullCofactor.oneModSubgroup) :
    outside s (toPrincipalIdeal (𝓞 K) K b) = p.normalizedPrincipalIdeal K b := by
  have hx := cleared P (oneModSubgroup_le_primeToSubgroup _ hb)
  rw [← remove,← outside_fixed s (outside {p} (toPrincipalIdeal (𝓞 K) K b))
    (fun q hq => hx q ((hs _).mpr hq))]
  have hp : p ∈ s := (hs p).mp (P.ht_eq ▸ P.ht)
  apply (FractionalIdeal.countEquiv K).injective
  apply Multiplicative.toAdd.injective
  ext q
  rw [FractionalIdeal.countEquiv_apply,FractionalIdeal.countEquiv_apply,outside_count,
    outside_count,outside_count]
  by_cases h : q = p
  · subst q; simp [hp]
  · simp [h]

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- Multiply the approximations at the finite primes. Away from s the
principal ideal of a is trivial, and on s the quotient is a ray unit. -/
lemma finite_product (m : Modulus K) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ p, 0 < m.finiteExponent p ↔ p ∈ s)
    (A : ∀ p : HeightOneSpectrum (𝓞 K), FiniteArtinSymbol K L p) (a : Kˣ)
    (ha : outside s (toPrincipalIdeal (𝓞 K) K a) = 1) :
    ∃ b : Kˣ, b / a ∈ m.oneModSubgroupFinitePart ∧
      (∀ v ∈ m.infinitePart, ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (b:K)) ∧
      (∏ p ∈ s, (A p).toFun (Units.map (algebraMap K (p.adicCompletion K)) a)) =
        (full K L (toPrincipalIdeal (𝓞 K) K (b / a)))⁻¹ := by
  have H (p : HeightOneSpectrum (𝓞 K)) :
      ∃ b : Kˣ, ∀ _ : p ∈ s, ∃ P : PrimePowerCofactor m p,
        b ∈ P.fullCofactor.oneModSubgroup ∧ b / a ∈ primary m p ∧
        (A p).toFun (Units.map (algebraMap K (p.adicCompletion K)) a) =
          (full K L (p.normalizedPrincipalIdeal K b))⁻¹ := by
    by_cases hp : p ∈ s
    · obtain ⟨P⟩ := cofactor m p ((finiteExponent_pos_iff_dvd _ _).mp ((hs _).mpr hp))
      obtain ⟨b,hb,h⟩ := finite_factor m p P (A p) a
      exact ⟨b,fun _ => ⟨P,hb,h⟩⟩
    · exact ⟨1,fun h => (hp h).elim⟩
  choose b hb using H
  let B := ∏ p ∈ s, b p
  have he : B / a ∈ m.oneModSubgroupFinitePart := by
    apply (mem_oneModSubgroupFinitePart m).mpr
    intro p hp
    apply primary_val m p hp
    have h := (hs _).mp hp
    obtain ⟨P,_,hd,_⟩ := hb p h
    rw [show B = _ from (Finset.prod_erase_mul s b h).symm, mul_div_assoc]
    apply (primary m p).mul_mem _ hd
    apply Subgroup.prod_mem
    intro q hq
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨Q,hq',_⟩ := hb q hq
    exact primary_other Q hne.symm hq'
  refine ⟨B,he,?_,?_⟩
  · intro v hv hr
    unfold B
    rw [Units.coe_prod,map_prod]
    refine Finset.prod_pos fun p hp => ?_
    obtain ⟨P,hp',_⟩ := hb p hp
    exact hp'.2 v hv hr
  have hfixed : outside s (toPrincipalIdeal (𝓞 K) K (B/a)) =
      toPrincipalIdeal (𝓞 K) K (B/a) := by
    apply outside_fixed
    intro p hp
    exact oneModSubgroup_le_primeToSubgroup _ he p ((hs p).mpr hp)
  rw [← hfixed,map_div,map_div,ha,div_one]
  unfold B
  rw [map_prod,map_prod,map_prod,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨P,hb',_,ht⟩ := hb p hp
  rw [normalize_outside hs P _ hb']
  exact ht

end NumberField.NFResidue
