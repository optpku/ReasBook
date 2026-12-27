/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.Index

/-! # Lemma 18.37 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

theorem normRelation_sum_relIndex_eq_zero {G : Type u} [Group G] [Fintype G] (Z T : Subgroup G)
    (hTZ : T ≤ Z) [(T.subgroupOf Z).Normal] (hTcyc : IsCyclic (Z ⧸ T.subgroupOf Z))
    (n : Subgroup G →₀ ℤ) (hn : IsNormRelation n) (d : ℕ) (hd : d ∣ T.relIndex Z) :
    ∑ U ∈ Finset.univ.filter (fun U : Subgroup G ↦ (T ⊓ U).relIndex (Z ⊓ U) = d),
      n U * Nat.card (Z ⊓ U : Subgroup G) = 0 := by
  classical
  have hpoint (g : G) : (∑ U : Subgroup G, if g ∈ U then n U else 0) = 0 := by
    have hs : (∑ U ∈ n.support, if g ∈ U then n U else 0) = ∑ U : Subgroup G, if g ∈ U then n U else 0 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro U _ hU
      have hu : n U = 0 := by simpa [Finsupp.mem_support_iff] using hU
      simp [hu]
    let c : MonoidAlgebra ℤ G →+ ℤ :=
      { toFun := fun f => f.coeff g
        map_zero' := rfl
        map_add' := by intros; rfl }
    have hc (f : MonoidAlgebra ℤ G) : c f = f.coeff g := rfl
    have h := hn
    unfold IsNormRelation at h
    have he := congrArg (fun f : MonoidAlgebra ℤ G => c f) h
    simp only [map_sum, map_zsmul, map_zero] at he
    simpa [hc, normElement_coeff, zsmul_eq_mul, mul_ite, ite_mul, Finset.sum_filter, hs] using he
  let Q := Z ⧸ T.subgroupOf Z
  letI : Group Q := inferInstanceAs (Group (Z ⧸ T.subgroupOf Z))
  letI : IsCyclic Q := hTcyc
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype (Subgroup Q) := Fintype.ofFinite (Subgroup Q)
  let q : Z →* Q := QuotientGroup.mk' (T.subgroupOf Z)
  let p (U : Subgroup G) : (Z ⊓ U : Subgroup G) →* Q := q.comp (Subgroup.inclusion (show Z ⊓ U ≤ Z from inf_le_left))
  let R (U : Subgroup G) : Subgroup Q := (p U).range
  let w (U : Subgroup G) : ℤ := n U * (Nat.card (p U).ker : ℤ)
  have hfiber (x : Q) : (∑ U : Subgroup G, if x ∈ R U then w U else 0) = 0 := by
    let X := {z : Z // q z = x}
    letI : Fintype X := Fintype.ofFinite X
    have hz : (∑ z : X, ∑ U : Subgroup G, if z.val.val ∈ U then n U else 0) = 0 := by
      exact Finset.sum_eq_zero fun z _ => hpoint z.val.val
    rw [Finset.sum_comm] at hz
    refine Eq.trans ?_ hz
    apply Finset.sum_congr rfl
    intro U _
    let S : Finset X := Finset.univ.filter fun z : X => z.val.val ∈ U
    let F := {a : (Z ⊓ U : Subgroup G) // p U a = x}
    have hc : S.card = Nat.card F := by
      let e : ↥S ≃ F :=
        { toFun := fun z => ⟨⟨z.val.val.val, z.val.val.property, (Finset.mem_filter.mp z.property).2⟩, z.val.property⟩
          invFun := fun a => ⟨⟨⟨a.val.val, a.val.property.1⟩, a.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val.property.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hcount : (∑ z : X, if z.val.val ∈ U then n U else 0) = n U * (S.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcount, hc]
    by_cases hx : x ∈ R U
    · rw [if_pos hx]
      obtain ⟨a, ha⟩ := hx
      let e : F ≃ (p U).ker :=
        { toFun := fun b => ⟨a⁻¹ * b.val, by
            change p U (a⁻¹ * b.val) = 1
            rw [map_mul, map_inv, ha, b.property, inv_mul_cancel]⟩
          invFun := fun b => ⟨a * b.val, by
            have hb : p U b.val = 1 := b.property
            rw [map_mul, ha, hb, mul_one]⟩
          left_inv := fun b => Subtype.ext (mul_inv_cancel_left a b.val)
          right_inv := fun b => Subtype.ext (inv_mul_cancel_left a b.val) }
      rw [Nat.card_congr e]
    · haveI : IsEmpty F := ⟨fun a => hx ⟨a.val, a.property⟩⟩
      simp [hx]
  let f (K : Subgroup Q) : ℤ := ∑ U : Subgroup G, if R U = K then w U else 0
  have hcombine (s : Finset (Subgroup Q)) : (∑ K ∈ s, f K) = ∑ U : Subgroup G, if R U ∈ s then w U else 0 := by
    dsimp only [f]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U _
    simp [Finset.sum_ite_eq]
  let up (K : Subgroup Q) := Finset.univ.filter fun L : Subgroup Q => K ≤ L
  have hup (K : Subgroup Q) : (∑ L ∈ up K, f L) = 0 := by
    have hgen : ∃ a : K, ∀ b : K, ∃ i : ℤ, a ^ i = b := by
      haveI : IsCyclic K := by
        infer_instance
      first
      | exact IsCyclic.exists_generator K
      | exact IsCyclic.exists_generator (G := K)
      | obtain ⟨h⟩ := (inferInstance : IsCyclic K)
        exact h
    obtain ⟨a, ha⟩ := hgen
    have hm (U : Subgroup G) : (a : Q) ∈ R U ↔ K ≤ R U := by
      refine ⟨fun h b hb => ?_, fun h => h a.property⟩
      obtain ⟨i, hi⟩ := ha ⟨b, hb⟩
      have hi' : (a : Q) ^ i = b := congrArg (fun z : K => (z : Q)) hi
      rw [← hi']
      exact (R U).zpow_mem h i
    rw [hcombine]
    simp only [up, Finset.mem_filter, Finset.mem_univ, true_and, ← hm]
    exact hfiber a.val
  have hf (K : Subgroup Q) : f K = 0 := by
    refine (measure (fun L : Subgroup Q => (up L).card)).wf.induction (C := fun L => f L = 0) K ?_
    intro L ih
    have hh := hup L
    rw [Finset.sum_eq_single L] at hh
    · exact hh
    · intro M hM hne
      have hlm : L ≤ M := (Finset.mem_filter.mp hM).2
      refine ih M ?_
      change (up M).card < (up L).card
      apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · intro J hJ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlm.trans (Finset.mem_filter.mp hJ).2⟩
      · intro hsub
        have hl : L ∈ up L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        exact hne (le_antisymm (Finset.mem_filter.mp (hsub hl)).2 hlm)
    · simp [up]
  have hlast : (∑ U : Subgroup G, if Nat.card (R U) = d then w U else 0) = 0 := by
    have h := hcombine (Finset.univ.filter fun K : Subgroup Q => Nat.card K = d)
    simpa [hf, ← Nat.card_eq_fintype_card] using h.symm
  refine Eq.trans ?_ (show (∑ U : Subgroup G, if Nat.card (R U) = d then w U else 0) * (d : ℤ) = 0 by rw [hlast, zero_mul])
  rw [Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U _
  have hk : (p U).ker = (T ⊓ U).subgroupOf (Z ⊓ U) := by
    apply SetLike.ext
    intro a
    change (⟨a.val, a.property.1⟩ : Z) ∈ q.ker ↔ a.val ∈ T ∧ a.val ∈ U
    have hq : q.ker = T.subgroupOf Z := by
      exact QuotientGroup.ker_mk' _
    rw [hq]
    exact ⟨fun h => ⟨h, a.property.2⟩, fun h => h.1⟩
  have hr : (p U).ker.index = Nat.card (R U) := by
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (p U)).toEquiv
  have hi : (T ⊓ U).relIndex (Z ⊓ U) = Nat.card (R U) := by
    change ((T ⊓ U).subgroupOf (Z ⊓ U)).index = _
    rw [← hk, hr]
  have hcard : Nat.card (p U).ker * Nat.card (R U) = Nat.card (Z ⊓ U : Subgroup G) := by
    rw [← hr]
    exact (p U).ker.card_mul_index
  rw [hi]
  by_cases he : Nat.card (R U) = d
  · rw [if_pos he, if_pos he, ← hcard, Nat.cast_mul, he]
    exact (mul_assoc _ _ _).symm
  · rw [if_neg he, if_neg he, zero_mul]

end NumberField
