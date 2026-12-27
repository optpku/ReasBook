/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Combine

@[expose] public noncomputable section
universe u
open scoped NumberField
open IsDedekindDomain
namespace NumberField.NFHasse
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {a : Kˣ}

set_option maxHeartbeats 1400000 in
open scoped Classical in
lemma arch_all (ha : IsLocalNormEverywhere K L a) (s : Finset (InfinitePlace K)) :
    a ∈ normUnitsOneModSubgroup (⟨⊤,top_ne_bot,↑s⟩ : Modulus K) L := by
  induction s using Finset.induction_on with
  | empty =>
    apply Subgroup.mem_sup.mpr
    refine ⟨1,Subgroup.one_mem _,a,⟨?_,?_⟩,one_mul _⟩
    · intro p hp
      exact (p.isPrime.ne_top (top_unique
        (Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd _ _).mp hp)))).elim
    · intro v hv
      exact (Finset.notMem_empty v hv).elim
  | @insert v s hv ih =>
    let n : Modulus K := ⟨⊤,top_ne_bot,↑s⟩
    have h : Disjoint (arch v) n := by
      apply (disjoint_iff_gcd_eq_one _ _).mpr
      apply modulus_ext
      · change (⊤ : Ideal (𝓞 K)) ⊔ ⊤ = ⊤
        simp
      · change ({v} : Set (InfinitePlace K)) ∩ ↑s = ∅
        ext x
        simp
        rintro rfl
        exact hv
    have he : (⟨⊤,top_ne_bot,↑(insert v s)⟩ : Modulus K) = arch v ⊔ n := by
      apply modulus_ext
      · change (⊤ : Ideal (𝓞 K)) = ⊤ ⊓ ⊤
        simp
      · change (↑(insert v s) : Set _) = {v} ∪ (↑s : Set _)
        ext x
        simp
    rw [he]
    exact join _ _ h (arch_mem ha v) ih

variable [IsCyclic Gal(L/K)]
set_option maxHeartbeats 1400000 in
open scoped Classical in
lemma lift_support (ha : IsLocalNormEverywhere K L a) (m : Modulus K)
    (s : Finset (HeightOneSpectrum (𝓞 K))) (hs : ∀ p ∈ s, 0 < m.finiteExponent p) :
    ∃ n : Modulus K, a ∈ normUnitsOneModSubgroup n L ∧ n.infinitePart = m.infinitePart ∧
      (∀ p ∈ s, n.finiteExponent p = m.finiteExponent p) ∧
      ∀ p, 0 < n.finiteExponent p → p ∈ s := by
  induction s using Finset.induction_on with
  | empty =>
    let S := m.infinitePart.toFinite.toFinset
    refine ⟨⟨⊤,top_ne_bot,↑S⟩,arch_all ha S,Set.Finite.coe_toFinset _,by simp,?_⟩
    intro p hp
    exact (p.isPrime.ne_top (top_unique
      (Ideal.dvd_iff_le.mp ((finiteExponent_pos_iff_dvd _ _).mp hp)))).elim
  | @insert p s hps ih =>
    obtain ⟨n,hn,hnm,hne,hns⟩ := ih (fun v hv => hs v (Finset.mem_insert_of_mem hv))
    let t := m.finiteExponent p
    have ht : 1 ≤ t := hs p (Finset.mem_insert_self _ _)
    have hp : p.asIdeal ^ t ≠ ⊥ := pow_ne_zero _ p.ne_bot
    let P := ofIdeal _ hp
    have hc : IsCoprime p.asIdeal n.finitePart := by
      apply Ideal.isCoprime_iff_sup_eq.mpr
      by_contra h
      exact hps (hns p ((finiteExponent_pos_iff_dvd _ _).mpr (Ideal.dvd_iff_le.mpr
        (le_sup_right.trans (p.isMaximal.eq_of_le h le_sup_left).ge))))
    have hd : Disjoint P n := by
      apply (disjoint_iff_gcd_eq_one _ _).mpr
      apply modulus_ext
      · exact (show IsCoprime (p.asIdeal ^ t) n.finitePart from hc.pow_left).sup_eq
      · exact Set.empty_inter _
    have hP (v) (hv : 0 < P.finiteExponent v) : v = p := by
      have hdv : v.asIdeal ∣ p.asIdeal ^ t := (finiteExponent_pos_iff_dvd _ _).mp hv
      exact HeightOneSpectrum.ext
        (p.isMaximal.eq_of_le v.isPrime.ne_top
          (Ideal.dvd_iff_le.mp (v.prime.dvd_of_dvd_pow hdv))).symm
    refine ⟨P ⊔ n, join P n hd (prime_power ha p t hp ht) hn,?_,?_,?_⟩
    · rw [infinitePart_sup,hnm]
      exact Set.empty_union _
    · intro v hv
      rw [finiteExponent_sup_eq]
      rcases Finset.mem_insert.mp hv with rfl|hv
      · have hz := Nat.eq_zero_of_not_pos (fun h => hps (hns _ h))
        rw [hz,max_eq_left (Nat.zero_le _)]
        exact NFLocalRay.exp_prime _ _ _
      · have hz : P.finiteExponent v = 0 :=
          Nat.eq_zero_of_not_pos fun h => hps ((hP v h) ▸ hv)
        rw [hz,max_eq_right (Nat.zero_le _),hne v hv]
    · intro v hv
      rw [finiteExponent_sup_eq,lt_max_iff] at hv
      exact Finset.mem_insert.mpr (hv.imp (hP v) (hns v))

set_option maxHeartbeats 1400000 in
lemma all_moduli (ha : IsLocalNormEverywhere K L a) (m : Modulus K) :
    a ∈ normUnitsOneModSubgroup m L := by
  let s := (exponentSupport_finite m).toFinset
  have hs (p) : p ∈ s ↔ 0 < m.finiteExponent p := Set.Finite.mem_toFinset _
  obtain ⟨n,hn,hi,hf,_⟩ := lift_support ha m s (fun p => (hs p).mp)
  obtain ⟨b,hb,c,hc,he⟩ := Subgroup.mem_sup.mp hn
  apply Subgroup.mem_sup.mpr
  refine ⟨b,hb,c,⟨?_,?_⟩,he⟩
  · intro p hp
    have heq := hf p ((hs p).mpr hp)
    rw [← heq] at hp ⊢
    exact hc.1 p hp
  · rw [← hi]
    exact hc.2

end NumberField.NFHasse
