/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic.Group
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Monotone.Defs
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

noncomputable section

open scoped BigOperators

universe u

namespace NumberField

namespace Ramification

variable {G : Type u} [Group G]

noncomputable def ramificationIndex (V : ℤ → Subgroup G) (σ : G) : ℕ :=
  Nat.card {i : ℕ | σ ∈ V (i : ℤ)}

open Classical in

noncomputable def ramificationIndexGH (H : Subgroup G) (V : ℤ → Subgroup G) (σ : G) : ℕ∞ :=
  ⨆ j : ℕ, if σ ∈ V ((j : ℤ) - 1) ⊔ H then (j : ℕ∞) else 0

def ramificationSubextension (H : Subgroup G) (V : ℤ → Subgroup G) (i : ℤ) : Subgroup G :=
  V i ⊓ H

open Classical in

noncomputable def subextensionIndex [Fintype G] (H : Subgroup G) (V : ℤ → Subgroup G)
    (σ : G) : ℚ :=
  (∑ τ : H, (ramificationIndex V (σ * τ) : ℚ)) /
    (Nat.card (ramificationSubextension H V 0) : ℚ)

/-- The counting description of `i(σ)`: an element lying in `V (j - 1)` but not in `V j` of a
descending filtration has index exactly `j`, i.e. `V_{j-1} \ V_j = {σ | i(σ) = j}`. -/
theorem ramificationIndex_eq_of_mem_notMem (V : ℤ → Subgroup G) (hV : Antitone V) (σ : G)
    (j : ℕ) (hj : σ ∈ V ((j : ℤ) - 1)) (hj' : σ ∉ V (j : ℤ)) :
    ramificationIndex V σ = j := by
  unfold ramificationIndex
  have he (i : ℕ) : σ ∈ V (i : ℤ) ↔ i < j := by
    constructor
    · intro hx
      by_contra! hi
      exact hj' (hV (by exact_mod_cast hi) hx)
    · intro hi
      exact hV (by omega) hj
  let e : {i : ℕ // σ ∈ V (i : ℤ)} ≃ Fin j :=
    { toFun := fun i => ⟨i, (he i).mp i.property⟩
      invFun := fun i => ⟨i, (he i).mpr i.isLt⟩
      left_inv := fun i => Subtype.ext rfl
      right_inv := fun i => Fin.ext rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin _)

theorem ramificationIndexGH_eq_top_iff (H : Subgroup G) (V : ℤ → Subgroup G) (σ : G) :
    ramificationIndexGH H V σ = ⊤ ↔ ∀ K : ℕ, ∃ j ≥ K, σ ∈ V ((j : ℤ) - 1) ⊔ H := by
  classical
  unfold ramificationIndexGH
  constructor
  · intro ht K
    by_contra hn
    have hb : (⨆ j : ℕ, if σ ∈ V ((j : ℤ) - 1) ⊔ H then (j : ℕ∞) else 0) ≤ (K : ℕ∞) := by
      apply iSup_le
      intro j
      split_ifs with hj
      · have hle : j ≤ K := by
          by_contra! hk
          exact hn ⟨j, hk.le, hj⟩
        exact_mod_cast hle
      · exact zero_le
    rw [ht] at hb
    simpa using hb
  · intro h
    exact ENat.eq_top_iff_forall_ge.mpr fun n => by
      obtain ⟨j, hj, hm⟩ := h n
      exact (ENat.coe_le_coe.mpr hj).trans (le_iSup_of_le j (by simp [hm]))

/-- The greatest-index description of `i^H_G(σ)` for a bounded element: if `σ` lies in
`V (j - 1) ⊔ H` but not in `V j ⊔ H`, then for a descending filtration `j` is the greatest
index with `σH ∩ V_{j-1} ≠ ∅`, so `i^H_G(σ) = j`. -/
theorem ramificationIndexGH_eq_of_mem_notMem (H : Subgroup G) (V : ℤ → Subgroup G)
    (hV : Antitone V) (σ : G) (j : ℕ) (hj : σ ∈ V ((j : ℤ) - 1) ⊔ H)
    (hj' : σ ∉ V (j : ℤ) ⊔ H) :
    ramificationIndexGH H V σ = (j : ℕ∞) := by
  classical
  unfold ramificationIndexGH
  apply le_antisymm
  · apply iSup_le
    intro k
    split_ifs with hk
    · have hkj : k ≤ j := by
        by_contra! hn
        have hle : (j : ℤ) ≤ (k : ℤ) - 1 := by omega
        exact hj' ((sup_le_sup (hV hle) le_rfl : V ((k : ℤ) - 1) ⊔ H ≤ V (j : ℤ) ⊔ H) hk)
      exact_mod_cast hkj
    · exact zero_le
  · exact le_iSup_of_le j (by simp [hj])

theorem ramificationSubextension_le (H : Subgroup G) (V : ℤ → Subgroup G) (i : ℤ) :
    ramificationSubextension H V i ≤ H := by
  change V i ⊓ H ≤ H
  exact inf_le_right

/-- Element-level description of the induced filtration: `x ∈ V''_i` if and only if `x ∈ V i`
and `x ∈ H`. This is the interface used to move between the upstairs coset `σH ∩ V_i` and the
subextension subgroup `V''_i`. -/
theorem mem_ramificationSubextension (H : Subgroup G) (V : ℤ → Subgroup G) (i : ℤ) (x : G) :
    x ∈ ramificationSubextension H V i ↔ x ∈ V i ∧ x ∈ H := by
  rfl

theorem ramificationSubextension_antitone (H : Subgroup G) (V : ℤ → Subgroup G)
    (hV : Antitone V) : Antitone (ramificationSubextension H V) := by
  intro a b hab
  change V b ⊓ H ≤ V a ⊓ H
  exact inf_le_inf (hV hab) le_rfl

theorem subextensionIndex_eq_of_mul_mem [Fintype G] (H : Subgroup G) (V : ℤ → Subgroup G)
    (σ : G) (τ : G) (hτ : τ ∈ H) : subextensionIndex H V (σ * τ) = subextensionIndex H V σ := by
  classical
  let t : H := ⟨τ, hτ⟩
  unfold subextensionIndex
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ ?_
  intro x
  change (ramificationIndex V ((σ * τ) * (x : G)) : ℚ) =
    (ramificationIndex V (σ * (τ * (x : G))) : ℚ)
  rw [mul_assoc]

open Classical in

theorem sum_ramificationIndex_eq_sum_card [Fintype G] (H : Subgroup G) (V : ℤ → Subgroup G)
    (hVtop : V (-1) = ⊤) (hVmono : Antitone V) (hVnormal : ∀ i, (V i).Normal) (hVfin : ∃ N : ℕ, V (N : ℤ) ≤ H) (σ : G)
    (hσ : σ ∉ H) :
    (∑ τ : H, ramificationIndex V (σ * τ)) =
      ∑ i ∈ Finset.range (ramificationIndexGH H V σ).toNat,
        Nat.card (ramificationSubextension H V i) := by
  classical
  obtain ⟨N, hN⟩ := hVfin
  have hout (t : H) : σ * (t : G) ∉ H := by
    intro ht
    exact hσ (by simpa [mul_assoc] using H.mul_mem ht (H.inv_mem t.property))
  have cut (Q : ℤ → Prop) (hq : Q (-1))
      (hm : ∀ a b : ℤ, a ≤ b → Q b → Q a)
      (hf : ∃ n : ℕ, ¬ Q (n : ℤ)) :
      ∃ m : ℕ, (∀ i : ℕ, Q (i : ℤ) ↔ i < m) ∧
        (∀ j : ℕ, Q ((j : ℤ) - 1) ↔ j ≤ m) := by
    let m := Nat.find hf
    have hn : ¬ Q (m : ℤ) := Nat.find_spec hf
    have hi (i : ℕ) : Q (i : ℤ) ↔ i < m := by
      constructor
      · intro hp
        by_contra hh
        have hh' : m ≤ i := Nat.le_of_not_gt hh
        exact hn (hm _ _ (by exact_mod_cast hh') hp)
      · intro hp
        by_contra hh
        exact (Nat.not_le_of_gt hp) (Nat.find_min' hf hh)
    refine ⟨m, hi, ?_⟩
    intro j
    cases j with
    | zero => simpa using hq
    | succ j =>
      have he : ((j.succ : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      rw [he, hi]
      omega
  obtain ⟨B, hB, hB'⟩ := cut (fun i => σ ∈ V i ⊔ H)
    (by simp [hVtop])
    (fun a b hab hx => (sup_le_sup (hVmono hab) le_rfl : V b ⊔ H ≤ V a ⊔ H) hx)
    ⟨N, by simpa [sup_eq_right.mpr hN] using hσ⟩
  have hcuts (t : H) : ∃ m : ℕ,
      (∀ i : ℕ, σ * (t : G) ∈ V (i : ℤ) ↔ i < m) ∧
      (∀ j : ℕ, σ * (t : G) ∈ V ((j : ℤ) - 1) ↔ j ≤ m) :=
    cut (fun i => σ * (t : G) ∈ V i) (by simp [hVtop])
      (fun _ _ hab hx => hVmono hab hx) ⟨N, fun hx => hout t (hN hx)⟩
  choose m hm using hcuts
  have hGH : ramificationIndexGH H V σ = (B : ℕ∞) := by
    unfold ramificationIndexGH
    apply le_antisymm
    · apply iSup_le
      intro j
      split_ifs with hj
      · exact_mod_cast (hB' j).1 hj
      · exact zero_le
    · exact le_iSup_of_le B (by simp [(hB' B).2 le_rfl])
  have hmidx (t : H) : ramificationIndex V (σ * (t : G)) = m t := by
    unfold ramificationIndex
    let e : {i : ℕ // σ * (t : G) ∈ V (i : ℤ)} ≃ Fin (m t) :=
      { toFun := fun i => ⟨i, ((hm t).1 i).mp i.property⟩
        invFun := fun i => ⟨i, ((hm t).1 i).mpr i.isLt⟩
        left_inv := fun i => Subtype.ext rfl
        right_inv := fun i => Fin.ext rfl }
    exact (Nat.card_congr e).trans (Nat.card_fin _)
  have hjn (i : ℕ) (t : H) (ht : σ * (t : G) ∈ V (i : ℤ)) :
      σ ∈ V (i : ℤ) ⊔ H := by
    have hx := (V (i : ℤ) ⊔ H).mul_mem
      ((le_sup_left : V (i : ℤ) ≤ V (i : ℤ) ⊔ H) ht)
      ((le_sup_right : H ≤ V (i : ℤ) ⊔ H) (H.inv_mem t.property))
    simpa [mul_assoc] using hx
  have hmle (t : H) : m t ≤ B := by
    by_contra hh
    exact (Nat.lt_irrefl B) ((hB B).1 (hjn B t ((hm t).1 B |>.2 (Nat.lt_of_not_ge hh))))
  have hpoint (t : H) : ramificationIndex V (σ * (t : G)) =
      ∑ i ∈ Finset.range B, if σ * (t : G) ∈ V (i : ℤ) then 1 else 0 := by
    rw [hmidx]
    simp only [(hm t).1]
    calc
      m t = ∑ _i ∈ Finset.range (m t), (1 : ℕ) := by simp
      _ = ∑ i ∈ Finset.range (m t), (if i < m t then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (hmle t))
        intro i _ hi
        simp [show ¬ i < m t from fun hh => hi (Finset.mem_range.mpr hh)]
  have hcount (i : ℕ) (hi : i ∈ Finset.range B) :
      (∑ t : H, if σ * (t : G) ∈ V (i : ℤ) then (1 : ℕ) else 0) =
        Nat.card (ramificationSubextension H V i) := by
    have hs : σ ∈ V (i : ℤ) ⊔ H := (hB i).2 (Finset.mem_range.mp hi)
    letI : (V (i : ℤ)).Normal := hVnormal (i : ℤ)
    have hp : ∃ a ∈ V (i : ℤ), ∃ b ∈ H, a * b = σ := by
      exact Subgroup.mem_sup_of_normal_left.mp hs
    obtain ⟨a, ha, b, hb, hab⟩ := hp
    let t₀ : H := ⟨b⁻¹, H.inv_mem hb⟩
    have ht₀ : σ * (t₀ : G) ∈ V (i : ℤ) := by
      change σ * b⁻¹ ∈ V (i : ℤ)
      simpa [← hab, mul_assoc] using ha
    have ed : {t : H // σ * (t : G) ∈ V (i : ℤ)} ≃
        ↥(ramificationSubextension H V i) := by
      change {t : H // σ * (t : G) ∈ V (i : ℤ)} ≃ ↥(V (i : ℤ) ⊓ H)
      refine { toFun := fun t => ⟨(t₀ : G)⁻¹ * (t.1 : G), ?_⟩
               invFun := fun x => ⟨⟨(t₀ : G) * (x : G), ?_⟩, ?_⟩
               left_inv := ?_
               right_inv := ?_ }
      · change (t₀ : G)⁻¹ * (t.1 : G) ∈ V (i : ℤ) ∧ (t₀ : G)⁻¹ * (t.1 : G) ∈ H
        refine ⟨?_, H.mul_mem (H.inv_mem t₀.property) t.1.property⟩
        have he : (σ * (t₀ : G))⁻¹ * (σ * (t.1 : G)) = (t₀ : G)⁻¹ * (t.1 : G) := by group
        rw [← he]
        exact (V (i : ℤ)).mul_mem ((V (i : ℤ)).inv_mem ht₀) t.property
      · exact H.mul_mem t₀.property x.property.2
      · change σ * ((t₀ : G) * (x : G)) ∈ V (i : ℤ)
        rw [← mul_assoc]
        exact (V (i : ℤ)).mul_mem ht₀ x.property.1
      · intro t
        apply Subtype.ext
        apply Subtype.ext
        change (t₀ : G) * ((t₀ : G)⁻¹ * (t.1 : G)) = (t.1 : G)
        group
      · intro x
        apply Subtype.ext
        change (t₀ : G)⁻¹ * ((t₀ : G) * (x : G)) = (x : G)
        group
    calc
      _ = Nat.card {t : H // σ * (t : G) ∈ V (i : ℤ)} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        first
        | rw [← Finset.sum_const_one, Finset.sum_filter]
        | rw [← Finset.card_eq_sum_ones, Finset.sum_filter]
        | simp [Finset.card_filter]
      _ = _ := Nat.card_congr ed
  have htotal : (∑ t : H, ramificationIndex V (σ * (t : G))) =
      ∑ i ∈ Finset.range B, Nat.card (ramificationSubextension H V i) := by
    calc
      _ = ∑ t : H, ∑ i ∈ Finset.range B, if σ * (t : G) ∈ V (i : ℤ) then 1 else 0 :=
        Finset.sum_congr rfl (fun t _ => hpoint t)
      _ = ∑ i ∈ Finset.range B, ∑ t : H, if σ * (t : G) ∈ V (i : ℤ) then 1 else 0 :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl hcount
  simpa only [hGH, ENat.toNat_coe] using htotal

end Ramification

end NumberField
