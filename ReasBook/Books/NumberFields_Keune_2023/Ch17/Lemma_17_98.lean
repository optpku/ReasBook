/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Notation_17_28
public import NumberFields_Keune_2023.Ch17.Remark_17_96_Chain
public import Mathlib.NumberTheory.LocalField.Basic

@[expose] public section

namespace NumberFieldText.Ch17

universe u

open scoped BigOperators
open NumberField.Ramification

theorem chainJump_eq_neg_one_iff_inertia_eq_bot
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel E] (ℓ : ℕ) (hℓ : ℓ.Prime) (hdegree : Module.finrank F E = ℓ)
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t) :
    t = -1 ↔ ramificationFiltration F E 0 = ⊥ := by
  have hcard : 1 < Nat.card Gal(E/F) := by
    rw [IsGalois.card_aut_eq_finrank F E, hdegree]
    exact hℓ.one_lt
  letI : Nontrivial Gal(E/F) := Finite.one_lt_card_iff_nontrivial.mp hcard
  rcases ht with ⟨hmin, htop, hbot⟩
  constructor
  · rintro rfl
    exact hbot 0 (by omega)
  · intro h
    by_contra hne
    have hzero : 0 ≤ t := by omega
    exact top_ne_bot ((htop 0 (by omega) hzero).symm.trans h)

theorem inverse_herbrand_cyclic_prime
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

    (ℓ : ℕ) (hℓ : ℓ.Prime) (hdegree : Module.finrank F E = ℓ) [IsCyclic Gal(E/F)]
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t)

    :
    let ψ := psi (herbrandPhiHomeomorph F E)
    (t = -1 ↔ ramificationFiltration F E 0 = ⊥) ∧
    (t = -1 →
      (∀ x : ℝ, x ≤ -1 → ψ x = (1 / (ℓ : ℝ)) * (x + 1) - 1) ∧
      (∀ x : ℝ, -1 ≤ x → ψ x = x)) ∧
    (0 ≤ t →
      (∀ x : ℝ, x ≤ (t : ℝ) → ψ x = x) ∧
      (∀ x : ℝ, (t : ℝ) ≤ x → ψ x = (ℓ : ℝ) * (x - (t : ℝ)) + (t : ℝ))) := by
  classical
  have hcard : Nat.card Gal(E/F) = ℓ := (IsGalois.card_aut_eq_finrank F E).trans hdegree
  have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hℓpos : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hdec : (ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F = ⊤ := by
    have hle : ramificationFiltration F E (-1) ≤
        (ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F :=
      Subgroup.map_subtype_le _
    rw [ht.2.1 (-1) le_rfl ht.1] at hle
    exact top_unique hle
  have hdeccard : Nat.card Gal(E/F) =
      Nat.card ((ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F) := by
    rw [hdec, Subgroup.card_top]
  have hinvert (x y : ℝ) (h : herbrandPhi F E y = x) :
      psi (herbrandPhiHomeomorph F E) x = y := by
    change (herbrandPhiHomeomorph F E).symm x = y
    rw [← h, ← herbrandPhiHomeomorph_apply F E y]
    exact (herbrandPhiHomeomorph F E).symm_apply_apply y
  refine ⟨chainJump_eq_neg_one_iff_inertia_eq_bot F E ℓ hℓ hdegree t ht, ?_, ?_⟩
  · intro htneg
    have hV (i : ℤ) (hi : 0 ≤ i) : Nat.card (ramificationFiltration F E i) = 1 := by
      rw [ht.2.2 i (by omega), Subgroup.card_bot]
    have hleft (x : ℝ) (hx : x ≤ -1) : herbrandPhi F E x = (ℓ : ℝ) * (x + 1) - 1 := by
      rw [herbrandPhi_of_le_neg_one F E x hx hdeccard, hcard, hV 0 le_rfl]
      simp
    have hright (x : ℝ) (hx : -1 ≤ x) : herbrandPhi F E x = x := by
      by_cases hx0 : x ≤ 0
      · exact herbrandPhi_of_mem_Icc_neg_one_zero F E x ⟨hx, hx0⟩
      · let m : ℕ := ⌊x⌋₊
        have hm : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
          ⟨Nat.floor_le (le_of_not_ge hx0), (Nat.lt_floor_add_one x).le⟩
        have hsum : (∑ k ∈ Finset.Icc 1 m, (Nat.card (ramificationFiltration F E (k : ℤ)) : ℝ)) =
            (m : ℝ) := by
          calc
            _ = ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hV (k : ℤ) (by omega), Nat.cast_one]
            _ = _ := by simp [Nat.card_Icc]
        rw [herbrandPhi_of_mem_Icc F E m x hm, hsum, hV 0 le_rfl, hV ((m : ℤ) + 1) (by omega)]
        simp
    refine ⟨?_, fun x hx ↦ hinvert x x (hright x hx)⟩
    intro x hx
    apply hinvert
    have htest : (1 / (ℓ : ℝ)) * (x + 1) - 1 ≤ -1 := by
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hℓpos.le)
        (show x + 1 ≤ 0 by linarith)
      linarith
    rw [hleft _ htest]
    field_simp
    ring
  · intro ht0
    let n := t.toNat
    have hn : (n : ℤ) = t := Int.toNat_of_nonneg ht0
    have hnR : (n : ℝ) = (t : ℝ) := by exact_mod_cast hn
    have ht0R : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
    have htopCard (i : ℤ) (hi0 : 0 ≤ i) (hi : i ≤ t) :
        Nat.card (ramificationFiltration F E i) = ℓ := by
      rw [ht.2.1 i (by omega) hi, Subgroup.card_top, hcard]
    have hbotCard (i : ℤ) (hi : t + 1 ≤ i) : Nat.card (ramificationFiltration F E i) = 1 := by
      rw [ht.2.2 i hi, Subgroup.card_bot]
    have hsumTop (m : ℕ) (hm : (m : ℤ) ≤ t) :
        (∑ k ∈ Finset.Icc 1 m, (Nat.card (ramificationFiltration F E (k : ℤ)) : ℝ)) =
          (m : ℝ) * (ℓ : ℝ) := by
      calc
        _ = ∑ _k ∈ Finset.Icc 1 m, (ℓ : ℝ) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [htopCard (k : ℤ) (by omega) (by
            have hk' := (Finset.mem_Icc.mp hk).2
            omega)]
        _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
    have hsumSplit (m : ℕ) (hm : t ≤ (m : ℤ)) :
        (∑ k ∈ Finset.Icc 1 m, (Nat.card (ramificationFiltration F E (k : ℤ)) : ℝ)) =
          (t : ℝ) * (ℓ : ℝ) + ((m : ℝ) - (t : ℝ)) := by
      have hnm : n ≤ m := by omega
      have hsplit : Finset.Icc 1 m = Finset.Icc 1 n ∪ Finset.Ioc n m := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Ioc n m) := by
        refine Finset.disjoint_left.mpr fun k hk hl ↦ ?_
        have hk' := (Finset.mem_Icc.mp hk).2
        have hl' := (Finset.mem_Ioc.mp hl).1
        omega
      have hsumBot :
          (∑ k ∈ Finset.Ioc n m, (Nat.card (ramificationFiltration F E (k : ℤ)) : ℝ)) =
            (m : ℝ) - (n : ℝ) := by
        calc
          _ = ∑ _k ∈ Finset.Ioc n m, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk' := (Finset.mem_Ioc.mp hk).1
            rw [hbotCard (k : ℤ) (by omega), Nat.cast_one]
          _ = _ := by simp [Nat.card_Ioc, Nat.cast_sub hnm]
      rw [hsplit, Finset.sum_union hdisj, hsumTop n (le_of_eq hn), hsumBot, hnR]
    have hbefore (x : ℝ) (hx : x < (t : ℝ)) : herbrandPhi F E x = x := by
      by_cases hneg : x ≤ -1
      · rw [herbrandPhi_of_le_neg_one F E x hneg hdeccard, hcard, htopCard 0 le_rfl ht0,
          div_self hℓR]
        ring
      · by_cases hx0 : x ≤ 0
        · exact herbrandPhi_of_mem_Icc_neg_one_zero F E x ⟨le_of_not_ge hneg, hx0⟩
        · let m : ℕ := ⌊x⌋₊
          have hm : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
            ⟨Nat.floor_le (le_of_not_ge hx0), (Nat.lt_floor_add_one x).le⟩
          have hmt : (m : ℤ) < t := by exact_mod_cast hm.1.trans_lt hx
          rw [herbrandPhi_of_mem_Icc F E m x hm, hsumTop m hmt.le,
            htopCard ((m : ℤ) + 1) (by omega) (by omega), htopCard 0 le_rfl ht0]
          field_simp
          ring
    have hafter (x : ℝ) (hx : (t : ℝ) ≤ x) :
        herbrandPhi F E x = (x - (t : ℝ)) / (ℓ : ℝ) + (t : ℝ) := by
      let m : ℕ := ⌊x⌋₊
      have hm : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
        ⟨Nat.floor_le (ht0R.trans hx), (Nat.lt_floor_add_one x).le⟩
      have htm : t ≤ (m : ℤ) := by
        by_contra! h
        have hle : (m : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (show (m : ℤ) + 1 ≤ t by omega)
        exact (not_lt_of_ge (hle.trans hx)) (Nat.lt_floor_add_one x)
      rw [herbrandPhi_of_mem_Icc F E m x hm, hsumSplit m htm,
        hbotCard ((m : ℤ) + 1) (by omega), htopCard 0 le_rfl ht0]
      push_cast
      field_simp
      ring
    constructor
    · intro x hx
      apply hinvert
      rcases lt_or_eq_of_le hx with h | h
      · exact hbefore x h
      · rw [h, hafter _ le_rfl]
        simp
    · intro x hx
      apply hinvert
      have hm : (t : ℝ) ≤ (ℓ : ℝ) * (x - (t : ℝ)) + (t : ℝ) := by
        have hnonneg := mul_nonneg hℓpos.le (sub_nonneg.mpr hx)
        linarith
      rw [hafter _ hm]
      field_simp
      ring

end NumberFieldText.Ch17
