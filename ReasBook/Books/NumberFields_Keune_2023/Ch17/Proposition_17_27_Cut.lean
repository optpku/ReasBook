/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Action

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open scoped ENat
variable {G : Type*} [Group G]

open scoped Classical in
lemma cut (V : ℤ → Subgroup G) (h₀ : V (-1) = ⊤) (hm : Antitone V)
    (σ : G) (hs : ∃ n : ℕ, σ ∉ V (n : ℤ)) :
    ∃ j : ℕ, σ ∈ V ((j:ℤ)-1) ∧ σ ∉ V (j:ℤ) := by
  refine ⟨Nat.find hs,?_,Nat.find_spec hs⟩
  by_cases h : Nat.find hs = 0
  · rw [h,Nat.cast_zero,zero_sub,h₀]
    trivial
  · have he : ((Nat.find hs:ℤ)-1) = ((↑(Nat.find hs-1)):ℤ) := by omega
    rw [he]
    exact not_not.mp (Nat.find_min hs (show Nat.find hs - 1 < Nat.find hs by omega))

lemma real_cut (V : ℤ → Subgroup G) (hm : Antitone V)
    (σ : G) (j : ℕ) (hp : σ ∈ V ((j : ℤ) - 1)) (hn : σ ∉ V (j : ℤ)) (x : ℝ) :
    σ ∈ (if x ≤ -1 then (⊤ : Subgroup G) else V ⌈x⌉) ↔ x ≤ (j:ℝ)-1 := by
  split_ifs with hx
  · exact iff_of_true (Subgroup.mem_top _) (by linarith [(Nat.cast_nonneg (α:=ℝ) j)])
  rw [← show (((j:ℤ)-1:ℤ):ℝ) = (j:ℝ)-1 by push_cast; rfl,← Int.ceil_le]
  exact ⟨fun h => by by_contra! he; exact hn (hm (by omega) h),fun h => hm h hp⟩

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma index_top_cast (V : ℤ → Subgroup G) (hm : Antitone V) (σ : G)
    (j : ℕ) (hp : σ ∈ V ((j : ℤ) - 1)) (hn : σ ∉ V (j : ℤ)) :
    ramificationIndexTop V σ = (j : ℕ∞) := by
  unfold ramificationIndexTop
  refine le_antisymm (iInf_le_of_le j (by rw [if_neg hn])) ?_
  refine le_iInf fun k => ?_
  split_ifs with h
  · exact le_top
  · have hj : j ≤ k := by
      by_contra! he
      exact h (hm (by omega) hp)
    exact_mod_cast hj

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]

set_option maxHeartbeats 1500000 in
lemma index_cut (σ : Gal(E/F)) (hσ : σ ≠ 1) :
    let V := ramificationFiltration F E
    let j := ramificationIndex V σ
    σ ∈ V ((j:ℤ)-1) ∧ σ ∉ V (j:ℤ) := by
  letI := field_dvr E
  obtain ⟨n,hn⟩ := exists_ramificationFiltration_eq_bot (F:=F) (E:=E)
  obtain ⟨j,hp,hm⟩ := cut _ (start F E) (ramificationFiltration_antitone F E) σ
    ⟨n,by rw [hn n le_rfl];exact fun h => hσ (Subgroup.mem_bot.mp h)⟩
  dsimp only
  rw [ramificationIndex_eq_of_mem_notMem _ (ramificationFiltration_antitone F E) σ j hp hm]
  exact ⟨hp,hm⟩

set_option maxHeartbeats 1500000 in
lemma span_index (σ : Gal(E/F)) (hσ : σ ≠ 1)
    (γ : O[E]) (hg : Algebra.adjoin O[F] {γ} = ⊤) :
    Ideal.span {γ - act F E σ γ} = P[E]^ramificationIndex (ramificationFiltration F E) σ := by
  letI := field_dvr E
  obtain ⟨hp,hn⟩ := index_cut F E σ hσ
  let j := ramificationIndex (ramificationFiltration F E) σ
  have hi (i : ℤ) : σ ∈ ramificationFiltration F E i ↔
      act F E σ γ - γ ∈ P[E]^(i+1).toNat :=
    mem_ramificationFiltration_iff_generator (lift F E σ) i γ hg
  have h1 := (hi ((j:ℤ)-1)).mp hp
  have h2 := mt (hi (j:ℤ)).mpr hn
  rw [sub_add_cancel,Int.toNat_natCast] at h1
  rw [show ((j:ℤ)+1).toNat = j+1 by omega] at h2
  rw [← neg_sub,Ideal.span_singleton_neg]
  exact span_of_order h1 h2

end NumberField.Ramification.Restriction
