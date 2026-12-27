/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Combine
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public noncomputable section
universe u
open scoped NumberField
open IsDedekindDomain
namespace NumberField.NFHasse
open Modulus InfinitePlace
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

lemma multiply (m n : Modulus K) (h : Disjoint m n) :
    Nat.card ((m ⊔ n).artinUnitQuotient L) =
      Nat.card (m.artinUnitQuotient L) * Nat.card (n.artinUnitQuotient L) := by
  rw [sup_eq_mul_of_disjoint h, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (comparison m n h))

set_option maxHeartbeats 1400000 in
lemma signs (v : InfinitePlace K) (hv : v.IsReal) : (oneUnits v).index = 2 := by
  apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨-1,fun h => ?_,?_⟩
  · have hh := (mem_oneUnits_iff.mp h) hv
    norm_num at hh
  intro b
  have hn : Completion.extensionEmbeddingOfIsReal hv (b : v.Completion) ≠ 0 :=
    (map_ne_zero _).mpr b.ne_zero
  rcases lt_or_gt_of_ne hn with h|h
  · left
    apply mem_oneUnits_iff.mpr
    intro hv'
    simpa using neg_pos.mpr h
  · exact Or.inr (mem_oneUnits_iff.mpr fun _ => h)

variable [FiniteDimensional K L] [IsGalois K L]
set_option maxHeartbeats 1400000 in
lemma arch_factor (v : InfinitePlace K) (hv : ¬ v.IsUnramifiedIn L) :
    Nat.card ((arch v).artinUnitQuotient L) = 2 := by
  obtain ⟨w,rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  let u := w.comap (algebraMap K L)
  letI : w.1.LiesOver u.1 := ⟨rfl⟩
  have hh := not_isUnramified_iff.mp (mt isUnramifiedIn_comap.mpr hv)
  unfold artinUnitQuotient normUnitsOneModSubgroup
  rw [arch_eq]
  refine (Nat.card_congr (Equiv.ofBijective _ (bijective_normQuotientMap K L u w))).trans ?_
  change (localNormSubgroup u w).index = 2
  rw [localNormSubgroup_eq_oneUnits_of_real_complex u w hh.2 hh.1]
  exact signs _ hh.2

set_option maxHeartbeats 1400000 in
open scoped Classical in
lemma arch_count (s : Finset (InfinitePlace K)) (hs : ∀ v ∈ s, ¬ v.IsUnramifiedIn L) :
    Nat.card ((⟨⊤,top_ne_bot,↑s⟩ : Modulus K).artinUnitQuotient L) = 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero]
    apply Subgroup.index_eq_one.mpr
    apply top_unique
    intro x _
    apply Subgroup.mem_sup.mpr
    refine ⟨1,Subgroup.one_mem _,x,⟨?_,?_⟩,one_mul _⟩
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
    unfold n at *
    rw [he,multiply _ _ h,arch_factor v (hs _ (Finset.mem_insert_self _ _)),
      Finset.card_insert_of_notMem hv,pow_succ',ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))]

end NumberField.NFHasse
