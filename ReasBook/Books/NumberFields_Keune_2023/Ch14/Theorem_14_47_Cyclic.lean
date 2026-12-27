/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Second
public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Abelian

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable [IsAbelianGalois K L] [IsCyclic Gal(L/K)]

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma cyclic_level (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (he : Nat.card (m.RelativeRayClassGroup L) = Module.finrank K L) :
    m.IsArtinMapFor L (full K L) := by
  by_cases h : Nonempty (HeightOneSpectrum (𝓞 K))
  swap
  · exact from_primes m hm he 1 (fun p _ => (h ⟨p⟩).elim)
  obtain ⟨p₀⟩ := h
  obtain ⟨σ,hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  apply with_aux p₀ σ
  intro V _ _ _ _ _ _ _ _ n _ x δ hx _ hd ht _ hr hδ
  let F := fixedField (Subgroup.zpowers δ)
  letI : IsCyclotomicExtension {n} F V := diagonal_cyclo hx ht δ _ hδ hd
  let d : Modulus F := m.induce F ⊔ cyclotomicModulus n (NeZero.ne n)
  have hc : d.IsArtinMapFor V (full F V) := cyclo_level (m.induce F) n (NeZero.ne n)
  have hf : δ ∈ F.fixingSubgroup := by
    unfold F
    rw [fixingSubgroup_fixedField]
    exact Subgroup.mem_zpowers _
  obtain ⟨a,ha⟩ := full_surj d hc.1.1 (F.fixingSubgroupEquiv ⟨δ,hf⟩)
  let b : m.coprimeSubgroup := ⟨relNorm K F a.val,relNorm_mem_coprimeSubgroup m
    (coprimeSubgroup_le ((le_iff_dvd (m.induce F) d).mp le_sup_left) a.property)⟩
  let c := QuotientGroup.mk' (m.relativeRaySubgroup L)
  apply from_primes m hm he (σ,c b)
  intro p hp
  obtain ⟨t,ht'⟩ := mem_powers_iff_mem_zpowers.mpr (hσ (full K L (HeightOneSpectrum.primeIdealUnit K p)))
  change σ ^ t = _ at ht'
  apply with_aux p (δ ^ t)
  intro W _ _ _ _ _ _ _ _ r _ y ρ hy hn hd' _ hb hr' hρ
  have hr'' : AlgEquiv.restrictNormalHom L (AlgEquiv.restrictNormalHom V ρ) =
      full K L (HeightOneSpectrum.primeIdealUnit K p) := by rw [hr',map_pow,hr,ht']
  let z : m.coprimeSubgroup := ⟨_,prime_mem m p hp⟩
  have hz : identifies m L ρ z := second m hm p hp hy hb hn hd' ρ hr'' hρ
  have hb' : identifies m L ρ (b ^ t) := by
    apply identify m L ρ F d le_sup_left hc (a ^ t)
    · change relNorm K F (a.val ^ t) = (relNorm K F a.val) ^ t
      exact map_pow _ _ _
    · change AlgEquiv.restrictScalarsHom K (full F V (a.val ^ t)) = _
      rw [map_pow,map_pow,hr',ha]
      rfl
  have heq : c b ^ t = c z := (map_pow c b t).symm.trans (unique_class m L ρ _ _ hb' hz)
  refine Subgroup.mem_zpowers_iff.mpr ⟨(t : ℤ),?_⟩
  rw [zpow_natCast]
  exact Prod.ext ht' heq
end NumberField.NFReciprocity
