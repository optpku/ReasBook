/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import NumberFields_Keune_2023.Ch4.Remark_4_135_ConjInv
public import NumberFields_Keune_2023.Ch4.Remark_4_136_TypeB
public import NumberFields_Keune_2023.Ch4.Lemma_4_147
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section

namespace RealQuadratic

theorem isTypeB_iff_trace_eq_floor {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (γ : Reduced (fieldDisc m)) :
    IsTypeB γ.toReal ↔ γ.toReal + γ.conj = (⌊γ.toReal⌋ : ℝ) := by
  have e := γ.trace_toReal hm hsf
  have ha : (γ.a:ℝ)≠0 := by exact_mod_cast γ.a_pos.ne'
  have e' : γ.toReal+γ.conj= -(γ.b:ℝ)/γ.a := by
    unfold Reduced.toReal Reduced.conj
    field_simp; ring
  simp only [IsTypeB,e,e']

theorem isTypeB_iff_dvd {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (γ : Reduced (fieldDisc m)) : IsTypeB γ.toReal ↔ γ.a ∣ γ.b := by
  have e := γ.trace_toReal hm hsf
  have ha : (γ.a:ℝ)≠0 := by exact_mod_cast γ.a_pos.ne'
  have ha' : 0 < 2*(γ.a:ℝ) := by exact_mod_cast (by linarith [γ.a_pos] : (0:ℤ)<2*γ.a)
  constructor
  · intro h
    change γ.toReal+conj γ.toReal = _ at h
    rw [e] at h
    have h' := (div_eq_iff ha).mp h
    refine ⟨-⌊γ.toReal⌋,?_⟩
    exact_mod_cast (show (γ.b:ℝ)=(γ.a:ℝ)*(-((⌊γ.toReal⌋:ℤ):ℝ)) by linarith only [h'])
  · rintro ⟨z,hz⟩
    apply (isTypeB_iff_trace_eq_floor hm hsf γ).mpr
    have trace : γ.toReal+γ.conj = -(z:ℝ) := by
      unfold Reduced.toReal Reduced.conj
      have hz' : (γ.b:ℝ)=(γ.a:ℝ)*(z:ℝ) := by exact_mod_cast hz
      field_simp; nlinarith only [hz']
    have hn : γ.conj < 0 := by
      unfold Reduced.conj; exact div_neg_of_neg_of_pos (by linarith [γ.reduced_lower]) ha'
    have hn' : -1 < γ.conj := by
      unfold Reduced.conj
      apply (lt_div_iff₀ ha').mpr; linarith [γ.reduced_mid]
    have fl : ⌊γ.toReal⌋ = -z := by
      apply Int.floor_eq_iff.mpr
      push_cast; constructor <;> linarith
    rw [trace,fl]; simp

def typeANcard {m : ℕ} (O : Set (Reduced (fieldDisc m))) : ℕ := (O ∩ {γ | IsTypeA γ}).ncard

theorem typeANcard_def {m : ℕ} (O : Set (Reduced (fieldDisc m))) :
    typeANcard O = (O ∩ {γ | IsTypeA γ}).ncard := rfl

def typeBNcard {m : ℕ} (O : Set (Reduced (fieldDisc m))) : ℕ :=
  (O ∩ {γ | IsTypeB γ.toReal}).ncard

theorem typeBNcard_def {m : ℕ} (O : Set (Reduced (fieldDisc m))) :
    typeBNcard O = (O ∩ {γ | IsTypeB γ.toReal}).ncard := rfl

def IsOrbitTypeI {m : ℕ} (O : Set (Reduced (fieldDisc m))) : Prop :=
  typeANcard O = 1 ∧ typeBNcard O = 1

theorem isOrbitTypeI_iff {m : ℕ} (O : Set (Reduced (fieldDisc m))) :
    IsOrbitTypeI O ↔ typeANcard O = 1 ∧ typeBNcard O = 1 := Iff.rfl

def IsOrbitTypeII {m : ℕ} (O : Set (Reduced (fieldDisc m))) : Prop :=
  typeANcard O = 2 ∧ typeBNcard O = 0

theorem isOrbitTypeII_iff {m : ℕ} (O : Set (Reduced (fieldDisc m))) :
    IsOrbitTypeII O ↔ typeANcard O = 2 ∧ typeBNcard O = 0 := Iff.rfl

def IsOrbitTypeIII {m : ℕ} (O : Set (Reduced (fieldDisc m))) : Prop :=
  typeANcard O = 0 ∧ typeBNcard O = 2

theorem isOrbitTypeIII_iff {m : ℕ} (O : Set (Reduced (fieldDisc m))) :
    IsOrbitTypeIII O ↔ typeANcard O = 0 ∧ typeBNcard O = 2 := Iff.rfl

theorem IsOrbitTypeI.not_isOrbitTypeII {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsOrbitTypeI O) : ¬ IsOrbitTypeII O := by intro hq; have := h.1; have := hq.1; omega

theorem IsOrbitTypeI.not_isOrbitTypeIII {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsOrbitTypeI O) : ¬ IsOrbitTypeIII O := by intro hq; have := h.1; have := hq.1; omega

theorem IsOrbitTypeII.not_isOrbitTypeIII {m : ℕ} {O : Set (Reduced (fieldDisc m))}
    (h : IsOrbitTypeII O) : ¬ IsOrbitTypeIII O := by intro hq; have := h.1; have := hq.1; omega

theorem isTypeA_iff_conjInv_eq {D : ℤ} (γ : Reduced D) :
    γ.conjInv = γ ↔ IsTypeA γ := by
  rw [isTypeA_iff]
  constructor
  · intro h; have := congrArg Reduced.c h; exact this.symm
  · intro h
    obtain ⟨a,b,c,rest⟩ := γ
    change c = -a at h
    subst c
    simp [Reduced.conjInv]

theorem isTypeB_iff_gaussMap_eq_conjInv {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    (γ : Reduced (fieldDisc m)) :
    Real.gaussMap γ.toReal = (γ.conjInv).toReal ↔ IsTypeB γ.toReal := by
  rw [isTypeB_iff_trace_eq_floor hm hsf, Reduced.toReal_conjInv]
  change (γ.toReal - ⌊γ.toReal⌋)⁻¹ = -1 / γ.conj ↔ _
  rw [show -1 / γ.conj = (-γ.conj)⁻¹ by simp [div_eq_mul_inv], inv_inj]
  constructor <;> intro h <;> linarith

theorem IsSelfConjOrbit.isTypeA_and_isTypeB_of_ncard_eq_one {m : ℕ} (hm : 1 < m)
    (hsf : Squarefree m) {O : Set (Reduced (fieldDisc m))} (hO : IsSelfConjOrbit O)
    (hcard : O.ncard = 1) {γ : Reduced (fieldDisc m)} (hγ : γ ∈ O) :
    IsTypeA γ ∧ IsTypeB γ.toReal := by
  obtain ⟨x,rfl⟩ := Set.ncard_eq_one.mp hcard
  replace hγ : γ = x := hγ
  subst x
  have hi : γ.conjInv = γ := hO.conjInv_mem (by simp : γ∈({γ}:Set _))
  obtain ⟨δ,hδ,he⟩ := hO.gaussMap_mem (by simp : γ∈({γ}:Set _))
  replace hδ : δ = γ := hδ
  exact ⟨(isTypeA_iff_conjInv_eq γ).mp hi,(isTypeB_iff_gaussMap_eq_conjInv hm hsf γ).mp (by simpa [hδ,hi] using he)⟩

theorem IsSelfConjOrbit.isOrbitTypeI_of_ncard_eq_one {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    {O : Set (Reduced (fieldDisc m))} (hO : IsSelfConjOrbit O) (hcard : O.ncard = 1) :
    IsOrbitTypeI O := by
  obtain ⟨x,rfl⟩ := Set.ncard_eq_one.mp hcard
  obtain ⟨hA,hB⟩ := hO.isTypeA_and_isTypeB_of_ncard_eq_one hm hsf hcard (by simp : x∈({x}:Set _))
  unfold IsOrbitTypeI typeANcard typeBNcard
  simp [Set.singleton_inter_of_mem,hA,hB]

private theorem card_cycle_reflection {X : Type*} [Finite X] (g i : X → X) (base : X)
    (invol : Function.Involutive i) (reverse : ∀ x, g (i (g x)) = i x)
    (cycle : ∀ x y, ∃ n : ℕ, (g^[n]) x = y) :
    Nat.card {y : X // i y = y} + Nat.card {y : X // i y = g y} = 2 := by
  let n := Function.minimalPeriod g base
  have hp : 0 < n := by
    obtain ⟨a,ha⟩ := cycle (g base) base
    exact Function.IsPeriodicPt.minimalPeriod_pos (n:=a+1) (by omega)
      (show Function.IsPeriodicPt g (a+1) base by
        change (g^[a+1]) base = base; simpa only [Function.iterate_succ_apply] using ha)
  have period (j : ℕ) : (g^[j%n]) base=(g^[j]) base := Function.iterate_mod_minimalPeriod_eq
  have eqmod (j k : ℕ) : (g^[j]) base=(g^[k]) base ↔ j%n = k%n := by
    rw [←period j,←period k]
    exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt j hp) (Nat.mod_lt k hp)
  have unique (j k : ℕ) (hj : j < n) (hk : k < n) :
      (g^[j]) base=(g^[k]) base ↔ j = k := by
    simpa [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] using eqmod j k
  obtain ⟨k₀,hk₀⟩ := cycle base (i base)
  let k := k₀ % n
  have hk : k < n := Nat.mod_lt _ hp
  have ik : (g^[k]) base = i base := (period k₀).trans hk₀
  have gi : Function.Injective g := by
    intro x y he
    apply invol.injective
    rw [←reverse x,←reverse y,he]
  have ri (j : ℕ) (x : X) : (g^[j]) (i ((g^[j]) x))=i x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply _ _ (i _),Function.iterate_succ_apply' _ _ x,reverse,ih]
  have e0 (j : ℕ) : i ((g^[j]) base)=(g^[j]) base ↔ (2*j)%n = k := by
    rw [← (gi.iterate j).eq_iff,ri,←ik,←Function.iterate_add_apply,eqmod,Nat.mod_eq_of_lt hk,two_mul,eq_comm]
  have e1 (j : ℕ) : i ((g^[j]) base)=g ((g^[j]) base) ↔ (2*j+1)%n = k := by
    rw [← (gi.iterate j).eq_iff,ri,←ik,←Function.iterate_succ_apply' g j base,
      ←Function.iterate_add_apply,eqmod,Nat.mod_eq_of_lt hk,show j+(j+1)=2*j+1 by omega,eq_comm]
  let T := {t : Fin (2*n) // t.val%n = k}
  let Y := {y : X // i y = y} ⊕ {y : X // i y = g y}
  let f : T → Y := fun t ↦
    if h : t.1.val % 2 = 0 then
      Sum.inl ⟨(g^[t.1.val/2]) base,(e0 _).mpr (by
        rw [show 2*(t.1.val/2)=t.1.val by omega]; exact t.2)⟩
    else Sum.inr ⟨(g^[t.1.val/2]) base,(e1 _).mpr (by
      rw [show 2*(t.1.val/2)+1 = t.1.val by omega]; exact t.2)⟩
  have jlt (t : T) : t.1.val/2 < n := by have := t.1.isLt; omega
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have e : a.1.val/2 = b.1.val/2 := by
        apply (unique _ _ (jlt a) (jlt b)).mp
        have hh := congrArg (fun y : Y ↦ Sum.elim Subtype.val Subtype.val y) hab
        dsimp [f] at hh
        split_ifs at hh <;> exact hh
      apply Subtype.ext; apply Fin.ext
      dsimp [f] at hab
      split_ifs at hab <;> omega
    · intro y
      have cover (x : X) : ∃ j < n, (g^[j]) base = x := by
        obtain ⟨j,hj⟩ := cycle base x
        exact ⟨j%n,Nat.mod_lt _ hp,(period j).trans hj⟩
      cases y with
      | inl a =>
        obtain ⟨j,hj,he⟩ := cover a.1
        have hm := (e0 j).mp (he ▸ a.2)
        let t : T := ⟨⟨2*j,by omega⟩,hm⟩
        refine ⟨t,?_⟩
        have he' : (2*j)/2 = j := by omega
        simp [f,t,he']
        exact congrArg Sum.inl (Subtype.ext he)
      | inr a =>
        obtain ⟨j,hj,he⟩ := cover a.1
        have hm := (e1 j).mp (he ▸ a.2)
        let t : T := ⟨⟨2*j+1,by omega⟩,hm⟩
        refine ⟨t,?_⟩
        have he' : (2*j+1)/2 = j := by omega
        simp [f,t,he']
        exact congrArg Sum.inr (Subtype.ext he)
  have two : Nat.card T = 2 := by
    let d : Bool → T := fun b ↦ if b then
      ⟨⟨k+n,by omega⟩,by simp [Nat.mod_eq_of_lt hk]⟩
      else ⟨⟨k,by omega⟩,Nat.mod_eq_of_lt hk⟩
    have b : Function.Bijective d := by
      constructor
      · intro p q he
        have h := congrArg (fun t : T ↦ t.1.val) he
        cases p <;> cases q
        · rfl
        · change k = k+n at h; omega
        · change k+n = k at h; omega
        · rfl
      · intro t
        have prop := t.2
        have low := t.1.isLt
        by_cases lt : t.1.val < n
        · exact ⟨false,Subtype.ext (Fin.ext (by change k = t.1.val; rwa [Nat.mod_eq_of_lt lt,eq_comm] at prop))⟩
        · have he : t.1.val-n = k := by
            rwa [Nat.mod_eq_sub_mod (by omega : n ≤ t.1.val),Nat.mod_eq_of_lt (by omega : t.1.val-n < n)] at prop
          exact ⟨true,Subtype.ext (Fin.ext (by change k+n = t.1.val; omega))⟩
    simpa using (Nat.card_congr (Equiv.ofBijective d b)).symm
  rw [←Nat.card_sum,←Nat.card_congr (Equiv.ofBijective f bij),two]

theorem IsSelfConjOrbit.typeANcard_add_typeBNcard {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    {O : Set (Reduced (fieldDisc m))} (hO : IsSelfConjOrbit O) :
    typeANcard O + typeBNcard O = 2 := by
  classical
  letI := hO.finite.fintype
  let i : O → O := fun x ↦ ⟨x.1.conjInv,hO.conjInv_mem x.2⟩
  let g : O → O := fun x ↦ ⟨(hO.gaussMap_mem x.2).choose,(hO.gaussMap_mem x.2).choose_spec.1⟩
  have hg (x : O) : Real.gaussMap x.1.toReal=(g x).1.toReal := (hO.gaussMap_mem x.2).choose_spec.2
  have hi : Function.Involutive i := fun x ↦ Subtype.ext (Reduced.conjInv_involutive x.1)
  have reverse (x : O) : g (i (g x)) = i x := Subtype.ext ((Reduced.toReal_injective hm hsf)
    ((hg (i (g x))).symm.trans (hO.conjInv_comm x.2 (g x).2 (hg x))))
  have hiter (j : ℕ) (x : O) : (Real.gaussMap^[j]) x.1.toReal = ((g^[j]) x).1.toReal := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',hg]
  have cycle (x y : O) : ∃ j : ℕ, (g^[j]) x = y := by
    obtain ⟨j,hj⟩ := hO.single_orbit x.2 y.2
    exact ⟨j,Subtype.ext ((Reduced.toReal_injective hm hsf) ((hiter j x).symm.trans hj))⟩
  have hA (x : O) : IsTypeA x.1 ↔ i x = x := by
    rw [←isTypeA_iff_conjInv_eq,Subtype.ext_iff]
  have hB (x : O) : IsTypeB x.1.toReal ↔ i x = g x := by
    rw [←isTypeB_iff_gaussMap_eq_conjInv hm hsf,hg,Subtype.ext_iff,eq_comm]
    exact ⟨fun h ↦ Reduced.toReal_injective hm hsf h,fun h ↦ congrArg Reduced.toReal h⟩
  let A : (O ∩ {γ | IsTypeA γ} : Set _) ≃ {x : O // i x = x} := {
    toFun x := ⟨⟨x.1,x.2.1⟩,(hA _).mp x.2.2⟩
    invFun x := ⟨x.1.1,x.1.2,(hA _).mpr x.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let B : (O ∩ {γ | IsTypeB γ.toReal} : Set _) ≃ {x : O // i x = g x} := {
    toFun x := ⟨⟨x.1,x.2.1⟩,(hB _).mp x.2.2⟩
    invFun x := ⟨x.1.1,x.1.2,(hB _).mpr x.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  change Nat.card _+Nat.card _ = 2
  rw [Nat.card_congr A,Nat.card_congr B]
  obtain ⟨x,hx⟩ := hO.nonempty
  exact card_cycle_reflection g i ⟨x,hx⟩ hi reverse cycle

theorem IsSelfConjOrbit.ncard_typeA_union_typeB_of_one_lt_ncard {m : ℕ} (hm : 1 < m)
    (hsf : Squarefree m) {O : Set (Reduced (fieldDisc m))} (hO : IsSelfConjOrbit O)
    (hcard : 1 < O.ncard) :
    (O ∩ ({γ : Reduced (fieldDisc m) | IsTypeA γ} ∪
      {γ : Reduced (fieldDisc m) | IsTypeB γ.toReal})).ncard = 2 := by
  rw [Set.inter_union_distrib_left]
  apply (Set.ncard_union_eq ?_ (hO.finite.inter_of_left _) (hO.finite.inter_of_left _)).trans
    (hO.typeANcard_add_typeBNcard hm hsf)
  apply Set.disjoint_left.mpr
  rintro γ ⟨hγ,hA⟩ ⟨_,hB⟩
  have hf : Real.gaussMap γ.toReal = γ.toReal := by
    have hs := (isTypeB_iff_gaussMap_eq_conjInv hm hsf γ).mpr hB
    rwa [(isTypeA_iff_conjInv_eq γ).mpr hA] at hs
  have subset : O ⊆ {γ} := by
    intro δ hδ
    obtain ⟨k,hk⟩ := hO.single_orbit hγ hδ
    exact (Reduced.toReal_injective hm hsf) (hk.symm.trans (Function.iterate_fixed hf k))
  exact (not_le.mpr hcard) (by simpa using Set.ncard_le_ncard subset (Set.finite_singleton _))

theorem IsSelfConjOrbit.isOrbitType_trichotomy {m : ℕ} (hm : 1 < m) (hsf : Squarefree m)
    {O : Set (Reduced (fieldDisc m))} (hO : IsSelfConjOrbit O) :
    IsOrbitTypeI O ∨ IsOrbitTypeII O ∨ IsOrbitTypeIII O := by
  have h := hO.typeANcard_add_typeBNcard hm hsf
  unfold IsOrbitTypeI IsOrbitTypeII IsOrbitTypeIII
  omega

end RealQuadratic
