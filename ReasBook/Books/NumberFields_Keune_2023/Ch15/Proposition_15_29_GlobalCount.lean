/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_29_GlobalMap

@[expose] public noncomputable section
universe u
open scoped NumberField
open IsDedekindDomain
namespace NumberField.NFPowersGlobal
open Modulus InfinitePlace
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (HeightOneSpectrum (𝓞 K))} {n : ℕ} {m : Modulus K}

lemma sign_rule (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty) :
    n = 2 ∨ nrRealPlaces K = 0 := by
  by_cases h : n = 2
  · exact Or.inl h
  obtain ⟨ζ,hζ⟩ := hζ
  exact Or.inr (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega : 2 < n)
    ((mem_primitiveRoots (by omega : 0 < n)).mp hζ))

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma sign_power (m : Modulus K) (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty) :
    (Modulus.nthPowerSubgroup n : Subgroup Kˣ) ≤ m.unitSignAtModulus.ker := by
  rintro _ ⟨a,_,rfl⟩
  apply MonoidHom.mem_ker.mpr
  change m.unitSignAtModulus (a^n) = _
  rw [map_pow]
  funext v
  rcases sign_rule hn hζ with rfl|h
  · change m.unitSignAtModulus a v ^ 2 = 1
    exact (show ∀ u : Multiplicative (ZMod 2), u^2 = 1 by decide) _
  · exact ((Fintype.card_eq_zero_iff.mp h).false ⟨v.1,v.2.2⟩).elim

set_option maxHeartbeats 1800000 in
lemma with_signs (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hf : Function.Surjective (diag S n))
    (hk : (diag S n).ker = (Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart)) :
    Nat.card (nthPowerOneModQuotient n m) =
      Nat.card (LocalProduct S n) * Nat.card m.realSignGroup := by
  let g := (diag S n).prod m.unitSignAtModulus
  have hg : g.ker = nthPowerOneMod n m := by
    have he : g.ker = (diag S n).ker ⊓ m.unitSignAtModulus.ker := by
      ext x
      rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩
    rw [he,hk,sup_inf_assoc_of_le _ (sign_power m hn hζ),nthPowerOneMod,
        oneModSubgroup_inf_oneModSubgroupFinitePart]
  have hs : Function.Surjective g := by
    rintro ⟨y,z⟩
    obtain ⟨a,rfl⟩ := hf y
    obtain ⟨b,hb⟩ := oneModSubgroupSign_surjective m (z / m.unitSignAtModulus a)
    have hb' : diag S n b.val = 1 := MonoidHom.mem_ker.mp (by
      rw [hk]
      exact (show m.oneModSubgroupFinitePart ≤ Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart from le_sup_right) b.property)
    refine ⟨b.val * a,Prod.ext ?_ ?_⟩
    · change diag S n (b.val * a) = _
      rw [map_mul,hb',one_mul]
    · change m.unitSignAtModulus (b.val * a) = z
      rw [map_mul,show m.unitSignAtModulus b.val = _ from hb,div_mul_cancel]
  change (nthPowerOneMod n m).index = _
  rw [← hg,Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective g hs,
     Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_prod]

open scoped Classical in
lemma sign_count (hm : m.infinitePart = Set.univ) :
    Nat.card m.realSignGroup = 2 ^ nrRealPlaces K := by
  have he : m.realPlaces = {v : InfinitePlace K | v.IsReal} := by
    ext v
    simp [realPlaces,hm]
  unfold realSignGroup
  rw [Nat.card_fun,he,Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)),Nat.card_zmod,
    Nat.card_eq_fintype_card]
  rfl

set_option maxHeartbeats 1800000 in
lemma finite_count (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hd : ∀ p : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ p.asIdeal → p ∈ S) :
    Nat.card (LocalProduct S n) = n ^ (2 * S.card) * n ^ Module.finrank ℚ K := by
  let I := Ideal.span {(n : 𝓞 K)}
  have hi : I ≠ ⊥ := by unfold I;rw [ne_eq,Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hn.ne'
  have hsub : Function.mulSupport (fun p : HeightOneSpectrum (𝓞 K) => p.maxPowDividing I) ⊆ ↑S := by
    intro p hp
    apply hd p
    rw [← Ideal.dvd_span_singleton]
    apply (Associates.count_ne_zero_iff_dvd hi p.irreducible).mp
    intro h
    exact hp (by simp [HeightOneSpectrum.maxPowDividing,h])
  have hI : (∏ p ∈ S, p.maxPowDividing I) = I := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ hsub]
    exact Ideal.finprod_heightOneSpectrum_factorization hi
  rw [LocalProduct,Nat.card_pi]
  simp_rw [local_card _ hn hζ]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul]
  congr 1
  rw [← Finset.prod_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)
      (fun p => Ideal.absNorm (p.maxPowDividing I)),← map_prod,hI,Ideal.absNorm_span_natCast,
        RingOfIntegers.rank]

set_option maxHeartbeats 1800000 in
lemma combine (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty) (s : ℕ) :
    n ^ (2 * s) * n ^ Module.finrank ℚ K * 2 ^ nrRealPlaces K =
      n ^ (2 * (s + Fintype.card (InfinitePlace K))) := by
  have ht : 2 ^ nrRealPlaces K = n ^ nrRealPlaces K := by
    rcases sign_rule hn hζ with rfl|h
    · rfl
    · simp [h]
  rw [ht,← pow_add,← pow_add,← card_add_two_mul_card_eq_rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  congr 1
  omega

end NumberField.NFPowersGlobal
