/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_21_Filtration
public import NumberFields_Keune_2023.Ch17.Notation_17_13
public import Mathlib.Data.Real.ENatENNReal
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Lemma 17.3 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

universe u

namespace NumberField

namespace Ramification

variable {G : Type u} [Group G] [Fintype G]

theorem subextensionIndex_eq_sum_relIndex (H : Subgroup G) (V : ℤ → Subgroup G)
    (hVtop : V (-1) = ⊤) (hVmono : Antitone V) (hVnormal : ∀ i, (V i).Normal)
    (hVfin : ∃ N : ℕ, V (N : ℤ) ≤ H) (σ : G)
    (hσ : σ ∉ H) :
    subextensionIndex H V σ =
      ∑ i ∈ Finset.range (ramificationIndexGH H V σ).toNat,
        (1 : ℚ) /
          ((ramificationSubextension H V i).relIndex (ramificationSubextension H V 0) : ℚ) := by
  classical
  have hsum := sum_ramificationIndex_eq_sum_card H V hVtop hVmono hVnormal hVfin σ hσ
  have hsumQ := congrArg (fun n : ℕ => (n : ℚ)) hsum
  push_cast at hsumQ
  rw [subextensionIndex, hsumQ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  let A := ramificationSubextension H V i
  let D := ramificationSubextension H V 0
  change (Nat.card A : ℚ) / (Nat.card D : ℚ) = 1 / (A.relIndex D : ℚ)
  have hle : A ≤ D := by
    change V (i : ℤ) ⊓ H ≤ V 0 ⊓ H
    exact inf_le_inf (hVmono (by omega : (0 : ℤ) ≤ (i : ℤ))) le_rfl
  have hc : A.relIndex D * Nat.card A = Nat.card D := by
    have hc := (A.subgroupOf D).index_mul_card
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at hc
    exact hc
  have hcQ : (A.relIndex D : ℚ) * (Nat.card A : ℚ) = (Nat.card D : ℚ) := by exact_mod_cast hc
  have hdpos : 0 < Nat.card D := Nat.card_pos
  have hd : (Nat.card D : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
  have ha : (A.relIndex D : ℚ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hcQ
    exact hd hcQ.symm
  apply (div_eq_div_iff hd ha).2
  simpa [mul_comm] using hcQ

open Classical in
/-- The restriction index with the identity value ∞, obtained from the
extended indices of all lifts and the ramification index |H ∩ V₀|. -/
noncomputable def subextensionIndexTop (H : Subgroup G) (V : ℤ → Subgroup G)
    (σ : G) : ℝ≥0∞ :=
  (∑ τ : H, (ramificationIndexTop V (σ * τ) : ℝ≥0∞)) /
    (Nat.card (ramificationSubextension H V 0) : ℝ≥0∞)

theorem subextensionIndexTop_eq_sum_relIndex (H : Subgroup G) (V : ℤ → Subgroup G)
    (hVtop : V (-1) = ⊤) (hVmono : Antitone V) (hVnormal : ∀ i, (V i).Normal)
    (hVfin : ∃ N : ℕ, V (N : ℤ) ≤ H) (σ : G) :
    subextensionIndexTop H V σ =
      ∑' i : ℕ, if (i : ℕ∞) < ramificationIndexGH H V σ then
        (1 : ℝ≥0∞) /
          ((ramificationSubextension H V i).relIndex (ramificationSubextension H V 0) : ℝ≥0∞)
      else 0 := by
  classical
  let D := ramificationSubextension H V 0
  have hD : 0 < Nat.card D := Nat.card_pos
  have hDne : (Nat.card D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  by_cases hσ : σ ∈ H
  · have hRel : ramificationIndexGH H V σ = ⊤ := by
      apply (ramificationIndexGH_eq_top_iff H V σ).2
      exact fun n ↦ ⟨n, le_rfl, (le_sup_right : H ≤ V ((n : ℤ) - 1) ⊔ H) hσ⟩
    have hI : ramificationIndexTop V (1 : G) = ⊤ := by
      simp [ramificationIndexTop]
    let t : H := ⟨σ⁻¹, H.inv_mem hσ⟩
    have ht : σ * (t : G) = 1 := mul_inv_cancel σ
    have hsum : (∑ τ : H, (ramificationIndexTop V (σ * τ) : ℝ≥0∞)) = ⊤ := by
      apply top_unique
      calc
        ⊤ = (ramificationIndexTop V (σ * (t : G)) : ℝ≥0∞) := by simp [ht, hI]
        _ ≤ _ := Finset.single_le_sum (f := fun τ : H ↦ (ramificationIndexTop V (σ * τ) : ℝ≥0∞))
            (fun _ _ ↦ zero_le) (Finset.mem_univ t)
    unfold subextensionIndexTop
    change (∑ τ : H, (ramificationIndexTop V (σ * τ) : ℝ≥0∞)) /
      (Nat.card D : ℝ≥0∞) = _
    rw [hsum, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
    rw [hRel]
    simp only [ENat.coe_lt_top, if_true]
    have hpos : (1 : ℝ≥0∞) / (Nat.card D : ℝ≥0∞) ≠ 0 :=
      (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)).ne'
    symm
    apply top_unique
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hpos]
    apply ENNReal.tsum_le_tsum
    intro i
    exact ENNReal.div_le_div_left
      (by exact_mod_cast Nat.le_of_dvd hD ((ramificationSubextension H V i).relIndex_dvd_card D)) _
  · obtain ⟨N, hN⟩ := hVfin
    have hRel : ramificationIndexGH H V σ ≠ ⊤ := by
      intro ht
      obtain ⟨j, hj, hm⟩ := (ramificationIndexGH_eq_top_iff H V σ).1 ht (N + 1)
      have hle : V ((j : ℤ) - 1) ≤ H := (hVmono (by omega)).trans hN
      exact hσ (by simpa [sup_eq_right.mpr hle] using hm)
    let B := (ramificationIndexGH H V σ).toNat
    have hB : (B : ℕ∞) = ramificationIndexGH H V σ := ENat.coe_toNat hRel
    have hIndex (τ : H) :
        (ramificationIndexTop V (σ * τ) : ℝ≥0∞) = (ramificationIndex V (σ * τ) : ℝ≥0∞) := by
      let x := σ * (τ : G)
      have hxN : x ∉ V (N : ℤ) := by
        intro hx
        exact hσ (by simpa [x, mul_assoc] using H.mul_mem (hN hx) (H.inv_mem τ.property))
      have hex : ∃ j : ℕ, x ∉ V (j : ℤ) := ⟨N, hxN⟩
      let j := Nat.find hex
      have hnot : x ∉ V (j : ℤ) := Nat.find_spec hex
      have hprev : x ∈ V ((j : ℤ) - 1) := by
        cases hj : j with
        | zero => simp [hVtop]
        | succ k =>
          have hk : k < Nat.find hex := by
            change k < j
            omega
          have hkm : x ∈ V (k : ℤ) := not_not.mp (Nat.find_min hex hk)
          have he : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
          rwa [he]
      have he : ramificationIndexTop V x = (j : ℕ∞) := by
        unfold ramificationIndexTop
        apply le_antisymm
        · exact iInf_le_of_le j (by simp [hnot])
        · apply le_iInf
          intro k
          split_ifs with hk
          · exact le_top
          · exact_mod_cast Nat.find_min' hex hk
      change (ramificationIndexTop V x : ℝ≥0∞) = (ramificationIndex V x : ℝ≥0∞)
      rw [he, ramificationIndex_eq_of_mem_notMem V hVmono x j hprev hnot]
      simp
    have hsum := sum_ramificationIndex_eq_sum_card H V hVtop hVmono hVnormal ⟨N, hN⟩ σ hσ
    have hsumE := congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)) hsum
    push_cast at hsumE
    unfold subextensionIndexTop
    simp_rw [hIndex]
    rw [hsumE]
    have htsum : (∑' i : ℕ, if (i : ℕ∞) < ramificationIndexGH H V σ then
        (1 : ℝ≥0∞) /
          ((ramificationSubextension H V i).relIndex (ramificationSubextension H V 0) : ℝ≥0∞)
      else 0) =
      ∑ i ∈ Finset.range B, (1 : ℝ≥0∞) /
        ((ramificationSubextension H V i).relIndex D : ℝ≥0∞) := by
      rw [← hB, tsum_eq_sum (s := Finset.range B)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (by exact_mod_cast Finset.mem_range.mp hi : (i : ℕ∞) < (B : ℕ∞))]
      · intro i hi
        rw [if_neg]
        exact_mod_cast fun hh ↦ hi (Finset.mem_range.mpr hh)
    rw [htsum, ENNReal.div_eq_inv_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    let A := ramificationSubextension H V i
    change (Nat.card D : ℝ≥0∞)⁻¹ * (Nat.card A : ℝ≥0∞) = 1 / (A.relIndex D : ℝ≥0∞)
    rw [← ENNReal.div_eq_inv_mul]
    have hle : A ≤ D := ramificationSubextension_antitone H V hVmono (by omega)
    have hc : A.relIndex D * Nat.card A = Nat.card D := by
      have hc := (A.subgroupOf D).index_mul_card
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at hc
      exact hc
    have hcE : (A.relIndex D : ℝ≥0∞) * (Nat.card A : ℝ≥0∞) = (Nat.card D : ℝ≥0∞) := by
      exact_mod_cast hc
    have hAne : (A.relIndex D : ℝ≥0∞) ≠ 0 := by intro hz; rw [hz, zero_mul] at hcE; exact hDne hcE.symm
    apply (ENNReal.div_eq_div_iff hAne (ENNReal.natCast_ne_top _) hDne (ENNReal.natCast_ne_top _)).2
    simpa [mul_comm] using hcE

end Ramification

end NumberField
