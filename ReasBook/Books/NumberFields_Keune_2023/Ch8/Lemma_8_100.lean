/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Definition_8_99_Division
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-! # Lemma 8.42 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

variable {G : Type u} [Group G]

/-- Count of conjugate cyclic subgroups: the number of bundled cyclic subgroups conjugate to
`Z = ⟨sigma⟩` is the index `(G : N_G(Z))` of the normalizer of `Z`. -/
theorem ncard_conjugate_zpowers [Finite G] (sigma : G) :
    Nat.card {S : CyclicSubgroups G //
        CyclicSubgroups.rel S (CyclicSubgroups.zpowers sigma)} =
      (Subgroup.normalizer (Subgroup.zpowers sigma : Set G)).index := by
  classical
  let act (g : G) (S : CyclicSubgroups G) : CyclicSubgroups G :=
    ⟨CyclicSubgroups.conjMap g S.subgroup, by
      letI := S.isCyclic
      let e := (MulAut.conj g).subgroupMap S.subgroup
      exact isCyclic_of_surjective e e.surjective⟩
  letI : MulAction G (CyclicSubgroups G) :=
    { smul := act
      one_smul S := CyclicSubgroups.ext (CyclicSubgroups.conjMap_one _)
      mul_smul g h S := CyclicSubgroups.ext (CyclicSubgroups.conjMap_conjMap h g _).symm }
  let Z := CyclicSubgroups.zpowers sigma
  have orbit : {S : CyclicSubgroups G | CyclicSubgroups.rel S Z} = MulAction.orbit G Z := by
    ext S
    constructor
    · rintro ⟨g,h⟩
      exact ⟨g, CyclicSubgroups.ext h.symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g,rfl⟩
  have stabilizer : MulAction.stabilizer G Z = Subgroup.normalizer (Z.subgroup : Set G) := by
    ext g
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, MulAction.mem_stabilizer_iff]
    exact ⟨congrArg CyclicSubgroups.subgroup, fun h => CyclicSubgroups.ext (S := g • Z) (T := Z) h⟩
  change Nat.card ({S : CyclicSubgroups G | CyclicSubgroups.rel S Z} : Set _) = _
  rw [Nat.card_coe_set_eq,orbit, ← MulAction.index_stabilizer,stabilizer]
  rfl

/-- The generating set `conjugateGenerators S` of a bundled cyclic subgroup `S`: the elements
`x : G` with `⟨x⟩ = S.subgroup`. -/
def conjugateGenerators (S : CyclicSubgroups G) : Set G :=
  {x : G | Subgroup.zpowers x = S.subgroup}

/-- Membership spec for `conjugateGenerators`: `x` generates `S` exactly when
`⟨x⟩ = S.subgroup`. -/
theorem mem_conjugateGenerators_iff (x : G) (S : CyclicSubgroups G) :
    x ∈ conjugateGenerators S ↔ Subgroup.zpowers x = S.subgroup := Iff.rfl

/-- Generator count: every bundled cyclic subgroup `S` conjugate to `Z = ⟨sigma⟩` has exactly
`(orderOf sigma).totient` many generators, i.e. the set `conjugateGenerators S` has that
cardinality. -/
theorem card_zpowers_generators_eq_totient [Finite G]
    (sigma : G) {S : CyclicSubgroups G}
    (hS : CyclicSubgroups.rel S (CyclicSubgroups.zpowers sigma)) :
    (conjugateGenerators S).ncard = (orderOf sigma).totient := by
  classical
  letI : Fintype S.subgroup := Fintype.ofFinite _
  letI := S.isCyclic
  have hcard : Nat.card S.subgroup = orderOf sigma := by
    obtain ⟨g,hg⟩ := hS
    rw [hg, ← Nat.card_zpowers sigma]
    exact (Nat.card_congr ((MulAut.conj g).subgroupMap (Subgroup.zpowers sigma)).toEquiv).symm
  have gen (x : S.subgroup) : Subgroup.zpowers (x : G) = S.subgroup ↔
      orderOf x = Fintype.card S.subgroup := by
    rw [← Nat.card_eq_fintype_card, ← orderOf_injective S.subgroup.subtype Subtype.coe_injective x,
      ← Nat.card_zpowers]
    constructor
    · intro h
      exact congrArg (fun H : Subgroup G => Nat.card H) h
    · intro h
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property)
      exact h.ge
  let e : (conjugateGenerators S) ≃ {x : S.subgroup // orderOf x = Fintype.card S.subgroup} :=
    { toFun z := by
        have h : Subgroup.zpowers z.val = S.subgroup := z.property
        have hx : z.val ∈ S.subgroup := h ▸ Subgroup.mem_zpowers z.val
        exact ⟨⟨z.val,hx⟩,(gen _).mp h⟩
      invFun z := ⟨z.val.val, (gen _).mpr z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    IsCyclic.card_orderOf_eq_totient (dvd_refl _), ← Nat.card_eq_fintype_card, hcard]

theorem ncard_divisionOfZpowers [Finite G] (sigma : G) :
    (division sigma).carrier.ncard =
      (orderOf sigma).totient *
        (Subgroup.normalizer (Subgroup.zpowers sigma : Set G)).index := by
  classical
  let C := {S : CyclicSubgroups G // CyclicSubgroups.rel S (CyclicSubgroups.zpowers sigma)}
  letI : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  letI : Finite (CyclicSubgroups G) := Finite.of_injective CyclicSubgroups.subgroup
    (fun _ _ h => CyclicSubgroups.ext h)
  letI : Fintype C := Fintype.ofFinite _
  have memDiv (x : G) : x ∈ (division sigma).carrier ↔
      CyclicSubgroups.rel (CyclicSubgroups.zpowers x) (CyclicSubgroups.zpowers sigma) :=
    divisions.mk_eq_mk_iff _ _
  let e : (division sigma).carrier ≃ (Σ S : C, conjugateGenerators S.val) :=
    { toFun x := ⟨⟨CyclicSubgroups.zpowers x.val, (memDiv _).mp x.property⟩, ⟨x.val,rfl⟩⟩
      invFun y := ⟨y.2.val, (memDiv _).mpr (by
        have h : CyclicSubgroups.zpowers y.2.val = y.1.val := CyclicSubgroups.ext y.2.property
        rw [h]
        exact y.1.property)⟩
      left_inv x := rfl
      right_inv y := by
        obtain ⟨⟨S,hS⟩,⟨x,hx⟩⟩ := y
        have heq : CyclicSubgroups.zpowers x = S := CyclicSubgroups.ext hx
        subst S
        rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  have count (S : C) : Nat.card (conjugateGenerators S.val) = (orderOf sigma).totient :=
    (Nat.card_coe_set_eq _).trans (card_zpowers_generators_eq_totient sigma S.property)
  simp_rw [count]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]
  exact congrArg ((orderOf sigma).totient * ·) (ncard_conjugate_zpowers sigma)

end NumberField
