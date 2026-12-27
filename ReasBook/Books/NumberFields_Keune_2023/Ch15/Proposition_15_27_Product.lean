/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_27_Index
public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Group
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.NumberTheory.LocalField.Basic
public import NumberFields_Keune_2023.Ch15.Proposition_15_27_Valuation

@[expose] public noncomputable section
namespace NumberField.NFPower
open Subgroup Multiplicative ValuativeRel IsNonarchimedeanLocalField
open scoped WithZero ValuativeRel
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
lemma index_Z (n : ℕ) :
    (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range.index = n := by
  have h : (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range.toAddSubgroup =
      AddSubgroup.zmultiples (n:ℤ) := by
    apply AddSubgroup.ext
    intro (z : ℤ)
    rw [AddSubgroup.mem_zmultiples_iff]
    change (∃ x : Multiplicative ℤ, x ^ n = ofAdd z) ↔ ∃ x : ℤ, x • (n:ℤ) = z
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x.toAdd, ?_⟩
      have he : n • x.toAdd = z := (toAdd_pow x n).symm.trans (congrArg toAdd hx)
      rw [zsmul_eq_mul,Int.cast_id,mul_comm,← Int.nsmul_eq_mul,he]
    · rintro ⟨x,rfl⟩
      exact ⟨ofAdd x,by rw [← ofAdd_nsmul,Int.nsmul_eq_mul,zsmul_eq_mul,Int.cast_id,mul_comm]⟩
  rw [← index_toAddSubgroup,h,Int.index_zmultiples,Int.natAbs_natCast]

variable {G H : Type*} [CommGroup G] [CommGroup H]

set_option maxHeartbeats 1800000 in
lemma index_split (e : G ≃* H × Multiplicative ℤ) (n : ℕ) :
    (powMonoidHom n : G →* G).range.index = (powMonoidHom n : H →* H).range.index * n := by
  have h : (powMonoidHom n : G →* G).range.map (e : G →* H × Multiplicative ℤ) =
      (powMonoidHom n : H →* H).range.prod
        (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range := by
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      change e (x^n) ∈ _
      rw [map_pow]
      exact ⟨⟨(e x).1,rfl⟩,⟨(e x).2,rfl⟩⟩
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      refine ⟨_,⟨e.symm (x,y),rfl⟩,?_⟩
      change e (e.symm (x,y)^n) = z
      rw [map_pow,MulEquiv.apply_symm_apply]
      exact Prod.ext hx hy
  rw [← index_map_equiv _ e,h,index_prod,index_Z]

set_option maxHeartbeats 1800000 in
lemma kernel_split (e : G ≃* H × Multiplicative ℤ) (n : ℕ) (hn : n ≠ 0) :
    Nat.card (powMonoidHom n : H →* H).ker = Nat.card (powMonoidHom n : G →* G).ker := by
  let t : (powMonoidHom n : H →* H).ker → (powMonoidHom n : G →* G).ker := fun x =>
    ⟨e.symm (x.val,1),by
      have hx : x.val ^ n = 1 := x.property
      rw [MonoidHom.mem_ker,powMonoidHom_apply,← map_pow,Prod.pow_def,hx,one_pow]
      exact e.symm.map_one⟩
  apply Nat.card_congr (Equiv.ofBijective t ?_)
  constructor
  · intro x y hxy
    exact Subtype.ext (congrArg Prod.fst (e.symm.injective (congrArg Subtype.val hxy)))
  · intro x
    have hx : x.val ^ n = 1 := x.property
    have he : (e x.val) ^ n = 1 := by rw [← map_pow,hx,map_one]
    have hz := congrArg (fun p => toAdd (Prod.snd p)) he
    change toAdd ((e x.val).2 ^ n) = 0 at hz
    rw [toAdd_pow, Int.nsmul_eq_mul] at hz
    have h2 : (e x.val).2 = 1 := toAdd.injective
      ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn))
    refine ⟨⟨(e x.val).1,congrArg Prod.fst he⟩,Subtype.ext ?_⟩
    change e.symm ((e x.val).1,1) = _
    rw [← h2,Prod.mk.eta,MulEquiv.symm_apply_apply]

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

set_option maxHeartbeats 1800000 in
lemma split_units : Nonempty (Kˣ ≃* 𝒪[K]ˣ × Multiplicative ℤ) := by
  let e := valueGroupWithZeroIsoInt K
  let f : ValueGroupWithZero K →*₀ ℤᵐ⁰ := { e.toMonoidHom with map_zero' := map_zero e }
  let v := Valuation.map f e.strictMono.monotone (valuation K)
  have hv : Function.Surjective v := e.surjective.comp ValuativeRel.valuation_surjective
  have he : v.IsEquiv (valuation K) := fun _ _ => e.strictMono.le_iff_le
  have hr : v.valuationSubring = (valuation K).valuationSubring := by
    ext x
    change v x ≤ 1 ↔ valuation K x ≤ 1
    simpa using he x 1
  have hu := NFUnits.split_val v hv
  rw [hr] at hu
  exact hu

set_option maxHeartbeats 1800000 in
lemma unit_factor (n : ℕ) (hn : (n : K) ≠ 0) :
    (powMonoidHom n : 𝒪[K]ˣ →* 𝒪[K]ˣ).range.index =
      Nat.card (powMonoidHom n : 𝒪[K]ˣ →* 𝒪[K]ˣ).ker * residueValuationPower K (valuationOfNat K n) := by
  obtain ⟨π,hπ,hp⟩ := uniformizer_coord K
  have h0 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hm : π ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [hp]; exact Ideal.subset_span (Set.mem_singleton π)
  have hne : 𝓂[K] ≠ ⊥ := by rw [hp,ne_eq,Ideal.span_singleton_eq_bot];exact h0
  have hi := valuationOfNat_of_natCast_ne_zero K n ((map_ne_zero (valuation K)).mpr hn)
  have hc (k : ℕ) : Nat.card (𝒪[K] ⧸ 𝓂[K] ^ k) = Nat.card 𝓀[K] ^ k :=
    cardQuot_pow_of_prime hne
  have ha : Ideal.span {n*π} = 𝓂[K]^(valuationOfNat K n + 1) := by
    rw [← Ideal.span_singleton_mul_span_singleton,hi,pow_succ,hp]
  haveI : Finite (𝒪[K] ⧸ Ideal.span {n*π}) := Nat.finite_of_card_ne_zero (by
    rw [ha,hc];exact pow_ne_zero _ Nat.card_pos.ne')
  have hn' : (n : 𝒪[K]) ≠ 0 := by
    intro h
    exact hn (by simpa using congrArg (algebraMap 𝒪[K] K) h)
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup (G := K)
  rw [unit_index n hn' hm h0,hi,hc,residueValuationPower]

end NumberField.NFPower
