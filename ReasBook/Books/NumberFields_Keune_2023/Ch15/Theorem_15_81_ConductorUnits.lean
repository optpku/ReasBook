/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Lemma_15_80

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFUnram
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFIndex NFSplit MulAction Multiplicative
variable [FiniteDimensional K L]

variable [IsAbelianGalois K L]
set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma kills_principal {m n : Modulus K} (hm : m.IsRepresentableModulo L)
    (hn : n.IsArtinMapFor L (full K L)) (a : Kˣ)
    (ha : a ∈ m.oneModSubgroup) (hi : toPrincipalIdeal (𝓞 K) K a ∈ n.coprimeSubgroup) :
    full K L (toPrincipalIdeal (𝓞 K) K a) = 1 := by
  by_contra h
  obtain ⟨ξ,hξ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(L/K) ℂ h
  let γ := (n.dualArtin L (full K L) hn.1 ξ).val
  have hg : γ ∈ DirichletChar.conormKernel n L :=
    on_kernel n γ ((NFCharacter.norm_iff n hn γ).mp (n.dualArtin L (full K L) hn.1 ξ).property)
  have hd : conductor γ ≤ m := (le_iff_dvd _ _).mpr (hm n γ hg)
  have hb := oneModSubgroup_antitone_of_le hd ha
  let I : n.coprimeSubgroup := ⟨_,hi⟩
  let J : (conductor γ).coprimeSubgroup := ⟨_,oneModSubgroup_le_primeToSubgroup _ hb⟩
  have hj : RayClassGroup.mk (conductor γ) J = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨a,hb,rfl⟩
  apply hξ
  change γ (RayClassGroup.mk n I) = 1
  exact (primitiveCharacter_induces γ I).trans
    (show primitiveCharacter γ (RayClassGroup.mk _ J) = 1 by rw [hj,map_one])

set_option maxHeartbeats 1800000 in
lemma kernel_at_good (p : HeightOneSpectrum (𝓞 K)) {m : Modulus K}
    (hm : m.IsRepresentableModulo L) (hp : ¬ p.asIdeal ∣ m.finitePart)
    (θ : (p.adicCompletion K)ˣ →* Gal(L/K)) (hθ : IsFiniteArtinAt p θ) :
    (p.adicCompletionIntegers K).units ≤ θ.ker := by
  obtain ⟨n,P,φ,hφ,hU,h⟩ := hθ
  have hd : ¬ p.asIdeal ∣ (m ⊔ P.fullCofactor).finitePart := by
    rw [← finiteExponent_pos_iff_dvd,finiteExponent_sup_eq,lt_max_iff]
    exact fun h => h.elim (fun h => hp ((finiteExponent_pos_iff_dvd _ _).mp h))
      (fun h => P.not_dvd_cofactor ((finiteExponent_pos_iff_dvd P.fullCofactor p).mp h))
  intro x hx
  letI : p.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  obtain ⟨b,hb,hx',_⟩ := approximate_pair p p _ hd x P.t 1
  rw [oneMod_sup_eq_inf] at hb
  let y := Units.map (algebraMap K (p.adicCompletion K)).toMonoidHom b
  have hu : y / x ∈ localRayUnits p P.t := by
    rw [mem_localRayUnits_iff_of_pos _ P.ht,Units.val_div_eq_div_val]
    exact hx'.2
  have ht : θ y = θ x := close_in_kernel p P.ht hU x y hx'
  have hu' : y / x ∈ (p.adicCompletionIntegers K).units := by
    rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    let v : Valuation (p.adicCompletion K) ℤᵐ⁰ := Valued.v
    have hh : v ((y / x).val - 1) < v 1 := by
      rw [map_one]
      refine lt_of_le_of_lt ((mem_localRayUnits_iff_of_pos _ P.ht _).mp hu) ?_
      change _ < WithZero.exp (0 : ℤ)
      exact WithZero.exp_lt_exp.mpr (neg_neg_of_pos (by exact_mod_cast P.ht))
    exact (v.map_eq_of_sub_lt hh).trans (map_one v)
  have hy : y ∈ (p.adicCompletionIntegers K).units := by
    simpa using (p.adicCompletionIntegers K).units.mul_mem hu' hx
  have hv : p.adicValuation K (b : p.adicCompletion K) = 0 :=
    (p.adicValuation_eq_zero_iff K y).mpr hy
  have he : p.normalizedPrincipalIdeal K b = toPrincipalIdeal (𝓞 K) K b := by
    rw [HeightOneSpectrum.normalizedPrincipalIdeal,hv,neg_zero,zpow_zero,mul_one]
  have hc : p.normalizedPrincipalIdeal K b ∈ n.coprimeSubgroup := by
    rw [← remove]
    exact cleared P (oneModSubgroup_le_primeToSubgroup _ hb.2)
  rw [he] at hc
  have hfull := full_artin n hφ.1.1 (show n.raySubgroup ≤ (full K L).ker from by
    rintro _ ⟨a,ha,rfl⟩
    rw [MonoidHom.mem_ker,show full K L (toPrincipalIdeal (𝓞 K) K a) = _ from
      agree n φ hφ ⟨_,oneModSubgroup_le_primeToSubgroup _ ha⟩]
    exact hφ.1.2 ⟨a,ha,rfl⟩)
  rw [MonoidHom.mem_ker,← ht]
  refine ((h ⟨b,hb.2⟩).trans (shifted P φ hφ _)).trans ?_
  change (full K L (p.normalizedPrincipalIdeal K b))⁻¹ = 1
  rw [he,kills_principal hm hfull b hb.1 hc,inv_one]

end NumberField.NFUnram
