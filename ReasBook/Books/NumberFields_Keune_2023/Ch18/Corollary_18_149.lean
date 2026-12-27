/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Theorem_18_147
public import NumberFields_Keune_2023.Ch18.Corollary_18_68_Log
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # Corollary 18.79 · Keune, *Number Fields* -/

@[expose] public noncomputable section

open scoped NumberField Pointwise
namespace NumberField
namespace PrimePairs
open NormZeta IntermediateField Subgroup
universe u v
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 900000 in
open scoped Classical in
lemma pair_cover {G : Type u} [Group G] [Fintype G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hn : Nat.card G = p * q)
    (ha : ¬ IsCyclic G) (C : Subgroup G) (hC : Nat.card C = p) [C.Normal]
    (g : G) (hg : g ≠ 1) : ∃! H, H ∈ insert C (lines C q) ∧ g ∈ H := by
  have hu (H : Subgroup G) (h : H ∈ insert C (lines C q) ∧ g ∈ H) : H = zpowers g := by
    rcases Finset.mem_insert.mp h.1 with rfl|hl
    · exact (sub_gen H hp hC hg h.2).symm
    · exact (sub_gen H hq (mem_lines.mp hl).2 hg h.2).symm
  refine ⟨zpowers g,⟨?_,mem_zpowers _⟩,hu⟩
  by_cases h : g ∈ C
  · rw [sub_gen C hp hC hg h];exact Finset.mem_insert_self _ _
  exact Finset.mem_insert_of_mem (mem_lines.mpr ⟨fun e => h (e ▸ mem_zpowers _),
    (Nat.card_zpowers g).trans (outside hp hq hn ha C hC h)⟩)

section Full
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]
local notation "𝔊" => Gal(L/K)

set_option maxHeartbeats 900000 in
open scoped Classical in
lemma pair_log {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
    (hn : Nat.card 𝔊 = p * q) (ha : ¬ IsCyclic 𝔊) :
    ∃ n : Subgroup 𝔊 →₀ ℤ, n ⊥ = 0 ∧ ∀ s : ℂ, 1 < s.re →
      elog L s = Finsupp.linearCombination ℤ (fun H : Subgroup 𝔊 => elog (fixedField H) s) n := by
  obtain ⟨C,hC⟩ := group_of_order (G:=𝔊) hp (by rw [hn]; exact dvd_mul_right _ _)
  letI := normal_large hp hq hle hn C hC
  have hcov := pair_cover hp hq hn ha C hC
  have hc : C ∉ lines C q := fun h => (mem_lines.mp h).1 rfl
  have hcnt := lines_card hp hq hn ha C hC
  have hC' : C ≠ ⊥ := fun e => hp.ne_one (hC.symm.trans (by rw [e,card_bot]))
  have hT : (⊤ : Subgroup 𝔊) ≠ ⊥ := fun e => hC' (le_bot_iff.mp (e ▸ (le_top : C ≤ ⊤)))
  let b := Finsupp.single C (1:ℤ) - Finsupp.single (⊤ : Subgroup 𝔊) (q:ℤ)
  have hb : b ⊥ = 0 := by simp [b,Finsupp.single_eq_of_ne hC'.symm,Finsupp.single_eq_of_ne hT.symm]
  have eq (s : ℂ) (hs : 1 < s.re) :
      (p:ℂ) * (q:ℂ) * elog (fixedField (⊤ : Subgroup 𝔊)) s + (p:ℂ) * elog L s =
        (p:ℂ) * elog (fixedField C) s +
        ∑ H ∈ lines C q, (q:ℂ) * elog (fixedField H) s := by
    have he := elog_cover _ hcov hs
    have htop : elog (fixedField (⊤ : Subgroup 𝔊)) s = elog K s := by
      rw [IsGalois.fixedField_top]
      exact elog_eq (botEquiv (F:=K) (E:=L)).toRingEquiv s
    rw [Finset.card_insert_of_notMem hc,Finset.sum_insert hc,hcnt,hn,hC,Nat.cast_add,
      Nat.cast_mul,Nat.cast_one,add_sub_cancel_right,← htop] at he
    rw [he]
    congr 1
    exact Finset.sum_congr rfl (fun H hH => by rw [(mem_lines.mp hH).2])

  have npc : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hpq : p = q
  · refine ⟨b + ∑ H ∈ lines C q, Finsupp.single H 1, ?_, ?_⟩
    · rw [Finsupp.add_apply,hb,zero_add,Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun H hH => Finsupp.single_eq_of_ne ?_
      exact fun e => hq.ne_one ((mem_lines.mp hH).2.symm.trans (by rw [← e,card_bot]))
    · intro s hs
      have he := eq s hs
      simp only [b,map_add,map_sub,map_sum,Finsupp.linearCombination_single,one_smul,
        zsmul_eq_mul,Int.cast_natCast]
      apply mul_left_cancel₀ npc
      rw [← Finset.mul_sum] at he
      rw [← hpq] at he ⊢
      linear_combination he
  · obtain ⟨D,hD⟩ := group_of_order (G:=𝔊) hq (by rw [hn];exact dvd_mul_left _ _)
    have hd : D ≠ ⊥ := fun e => hq.ne_one (hD.symm.trans (by rw [e,card_bot]))
    refine ⟨b + Finsupp.single D (q:ℤ), ?_, ?_⟩
    · rw [Finsupp.add_apply,hb,Finsupp.single_eq_of_ne hd.symm,add_zero]
    · intro s hs
      have he := eq s hs
      have hd' (H : Subgroup 𝔊) (hH : H ∈ lines C q) :
          (q:ℂ) * elog (fixedField H) s = (q:ℂ) * elog (fixedField D) s := by
        obtain ⟨g,hg⟩ := meta_conj hp hq hpq hn D H hD (mem_lines.mp hH).2
        rw [← hg,elog_conjugate]
      rw [Finset.sum_congr rfl hd',Finset.sum_const,nsmul_eq_mul,hcnt] at he
      simp only [b,map_add,map_sub,Finsupp.linearCombination_single,one_smul,
        zsmul_eq_mul,Int.cast_natCast]
      apply mul_left_cancel₀ npc
      linear_combination he

end Full

section Transfer
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [NumberField K]
    [NumberField L] [FiniteDimensional K L] [IsGalois K L]

set_option maxHeartbeats 900000 in
lemma fixed_log_change (F : IntermediateField K L) (H : Subgroup Gal(L/F)) (s : ℂ) :
    elog (fixedField (H.map (AlgEquiv.restrictScalarsHom K))) s =
      elog (fixedField H) s := by
  let f : Gal(L/F) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  have he (x : L) : x ∈ fixedField (H.map f) ↔ x ∈ fixedField H := by
    rw [mem_fixedField_iff,mem_fixedField_iff]
    constructor
    · exact fun h g hg => h _ ⟨g,hg,rfl⟩
    · rintro h _ ⟨g,hg,rfl⟩
      exact h g hg
  let e : fixedField (H.map f) ≃+* fixedField H := {
    toEquiv := (Equiv.refl L).subtypeEquiv he
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
  exact elog_eq e s

set_option maxHeartbeats 900000 in
lemma transfer_log (F : IntermediateField K L)
    (n : Subgroup Gal(L/F) →₀ ℤ) (hn : n ⊥ = 0)
    (hl : ∀ s : ℂ, 1 < s.re → elog L s =
      Finsupp.linearCombination ℤ (fun H : Subgroup Gal(L/F) => elog (fixedField H) s) n) :
    ∃ m : Subgroup Gal(L/K) →₀ ℤ, (∀ H ∈ m.support, H ≠ ⊥) ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = ∏ H ∈ m.support,
        dedekindZeta (fixedField H) s ^ m H := by
  let f : Gal(L/F) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  let d (H : Subgroup Gal(L/F)) := H.map f
  let m := Finsupp.mapDomain d n
  refine ⟨m,?_,?_⟩
  · rintro _ hi rfl
    apply Finsupp.mem_support_iff.mp hi
    apply Finsupp.mapDomain_of_not_mem_image_support
    rintro ⟨J,hJ,he⟩
    have hj : J = ⊥ := (J.map_eq_bot_iff_of_injective (f:=f)
      (AlgEquiv.restrictScalars_injective K)).mp he
    exact Finsupp.mem_support_iff.mp hJ (hj ▸ hn)
  · intro s hs
    have he : elog L s =
        Finsupp.linearCombination ℤ (fun H : Subgroup Gal(L/K) => elog (fixedField H) s) m := by
      unfold m
      rw [hl s hs,Finsupp.linearCombination_mapDomain]
      have hfun : ((fun H : Subgroup Gal(L/K) => elog (fixedField H) s) ∘ d) =
          fun H : Subgroup Gal(L/F) => elog (fixedField H) s :=
        funext fun H => fixed_log_change F H s
      rw [hfun]
    rw [← elog_exp L hs,he,Finsupp.linearCombination_apply,Finsupp.sum,Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro H _
    rw [zsmul_eq_mul,Complex.exp_int_mul,elog_exp _ hs]
end Transfer
end PrimePairs

set_option maxHeartbeats 900000 in
theorem exists_dedekindZeta_product_of_not_stronglyExceptional
    {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L] (hG : ¬ StronglyExceptional Gal(L/K)) :
    ∃ n : Subgroup Gal(L/K) →₀ ℤ, (∀ H ∈ n.support, H ≠ ⊥) ∧
      ∀ s : ℂ, 1 < s.re →
        dedekindZeta L s = ∏ H ∈ n.support,
          dedekindZeta (IntermediateField.fixedField H) s ^ n H := by
  obtain ⟨U,p,q,hp,hq,hn,hU⟩ := of_not_not (mt
    (stronglyExceptional_iff_no_noncyclic_subgroup_order_mul_primes Gal(L/K)).mpr hG)
  let F := IntermediateField.fixedField U
  let e : U ≃* Gal(L/F) := IntermediateField.subgroupEquivAlgEquiv U
  letI : IsGalois F L := IsGalois.tower_top_of_isGalois K F L
  have hc : Nat.card Gal(L/F) = p*q := (Nat.card_congr e.toEquiv).symm.trans hn
  have hne : ¬ IsCyclic Gal(L/F) := mt e.isCyclic.mpr hU
  rcases le_total q p with h|h
  · obtain ⟨n,hn,hl⟩ := PrimePairs.pair_log hp hq h hc hne
    exact PrimePairs.transfer_log F n hn hl
  · obtain ⟨n,hn,hl⟩ := PrimePairs.pair_log hq hp h (hc.trans (mul_comm _ _)) hne
    exact PrimePairs.transfer_log F n hn hl

end NumberField
