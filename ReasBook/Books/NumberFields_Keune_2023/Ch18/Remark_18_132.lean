/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_133_Exceptional

/-! # Lemma 18.66 · Keune, *Number Fields* -/

@[expose] public section

open scoped ArithmeticFunction.Moebius

noncomputable section

universe u

namespace NumberField

open Classical in
/-- For a finite group `G`, `e_G(d)` is the number of cyclic subgroups `K ≤ G` of order `d`,
i.e. the cardinality of the finite set of subgroups `K` with `IsCyclic K` and `Nat.card K = d`. -/
def cyclicSubgroupCount (G : Type u) [Group G] [Fintype G] (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun K : Subgroup G ↦ IsCyclic ↥K ∧ Nat.card ↥K = d)).card

open Classical in
/-- Unfolding of the cyclic subgroup count: `e_G(d)` is the cardinality of the finite set of
cyclic subgroups of `G` of order `d`. -/
theorem cyclicSubgroupCount_def (G : Type u) [Group G] [Fintype G] (d : ℕ) :
    cyclicSubgroupCount G d
      = (Finset.univ.filter (fun K : Subgroup G ↦ IsCyclic K ∧ Nat.card K = d)).card := rfl

open Classical in

theorem trivialNormCoeff_eq_sum_moebius_mul_cyclicSubgroupCount {G : Type u} [Group G]
    [Fintype G] (hn : 1 < Nat.card G) :
    trivialNormCoeff G
      = ∑ d ∈ (Finset.range (Nat.card G + 1)).filter (fun d ↦ d ∣ Nat.card G),
          (μ d : ℤ) * (cyclicSubgroupCount G d : ℤ) := by
  classical
  let S := Finset.univ.filter (fun K : Subgroup G ↦ IsCyclic K)
  let D := (Finset.range (Nat.card G + 1)).filter (fun d ↦ d ∣ Nat.card G)
  have hmem : ∀ K ∈ S, Nat.card K ∈ D := by
    intro K _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd Nat.card_pos K.card_subgroup_dvd_card)),
      K.card_subgroup_dvd_card⟩
  change (∑ K ∈ S, μ (Nat.card K)) = ∑ d ∈ D, _
  rw [← Finset.sum_fiberwise_of_maps_to' hmem (fun d ↦ (μ d : ℤ))]
  apply Finset.sum_congr rfl
  intro d _
  simp [S, Finset.filter_filter, cyclicSubgroupCount, mul_comm]

end NumberField
