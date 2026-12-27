/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Theorem_18_65
public import NumberFields_Keune_2023.Ch12.Proposition_12_84_Upsilon
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public noncomputable section
open scoped NumberField Pointwise
namespace NumberField.NormZeta
open Module IntermediateField MulAction
universe u
set_option backward.isDefEq.respectTransparency false

def elog (K : Type u) [Field K] [NumberField K] (s : ℂ) :=
  ∑' P : Pr K, term s (Ideal.absNorm P.1)

set_option maxHeartbeats 760000 in
lemma elog_eq {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (s : ℂ) : elog K s = elog L s := by
  let r := RingOfIntegers.mapRingEquiv e
  let f : Pr L ≃ Pr K := (Ideal.relIsoOfBijective r r.bijective).toEquiv.subtypeEquiv
    (fun _ => (Ideal.isMaximal_comap_iff_of_bijective r r.bijective).symm)
  unfold elog
  rw [← f.tsum_eq]
  refine tsum_congr fun P => congrArg (term s) ?_
  change Nat.card (𝓞 K ⧸ Ideal.comap r P.1) = Nat.card (𝓞 L ⧸ P.1)
  exact Nat.card_congr (Ideal.quotientEquiv _ _ r (Ideal.map_comap_of_surjective
    r.toRingHom r.surjective P.1).symm).toEquiv

lemma elog_exp (K : Type u) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (elog K s) = dedekindZeta K s := (euler K hs).2

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]

local notation "𝔊" => Gal(L/K)
local notation "ℒ[" H "]" => elog (fixedField H)

set_option maxHeartbeats 760000 in
lemma elog_conjugate (D : Subgroup 𝔊) (g : 𝔊) (s : ℂ) :
    ℒ[D.map (MulAut.conj g).toMonoidHom] s = ℒ[D] s := by
  let C := D.map (MulAut.conj g).toMonoidHom
  have h (x : L) : x ∈ fixedField D ↔ g x ∈ fixedField C := by
    constructor
    · intro hx σ
      obtain ⟨τ,hτ,e⟩ := σ.2
      have ht := hx (⟨τ,hτ⟩ : D)
      change τ x = x at ht
      change σ.val (g x) = g x
      rw [← e]
      change g (τ (g.symm (g x))) = g x
      rw [g.symm_apply_apply,ht]
    · intro hx τ
      have ht := hx (⟨_,show (MulAut.conj g) τ.1 ∈ C from ⟨_,τ.2,rfl⟩⟩ : C)
      change g (τ.1 (g.symm (g x))) = g x at ht
      rw [g.symm_apply_apply] at ht
      exact g.injective ht
  let e : fixedField D ≃+* fixedField C := {
    toEquiv := g.toEquiv.subtypeEquiv h
    map_mul' := fun _ _ => Subtype.ext (g.map_mul _ _)
    map_add' := fun _ _ => Subtype.ext (g.map_add _ _) }
  exact (elog_eq e s).symm

set_option maxHeartbeats 760000 in
lemma elog_norm (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) {s : ℂ} (hs : 1 < s.re) :
    Finsupp.linearCombination ℤ (fun U : Subgroup 𝔊 => (Nat.card U : ℂ) * ℒ[U] s) n = 0 := by
  let f (U : Subgroup 𝔊) (Q : Pr L) := (n U : ℂ) *
    ((Nat.card (stabilizer 𝔊 Q.1 ⊓ U : Subgroup 𝔊) : ℂ) * term s (Ideal.absNorm (lower U Q).1))
  let a (U : Subgroup 𝔊) := (n U : ℂ) * ((Nat.card U : ℂ) * ℒ[U] s)
  have hf (U : Subgroup 𝔊) : HasSum (f U) (a U) :=
    (lift_sum (lower U) (fun Q => Nat.card (stabilizer 𝔊 Q.1 ⊓ U : Subgroup 𝔊)) (Nat.card U)
      (fiber_finite U) (total_weight U) _ (euler (fixedField U) hs).1).mul_left _
  have hh := hasSum_sum (s:=n.support) (f:=f) (a:=a) (fun U _ => hf U)
  have he := hh.unique (hasSum_zero.congr_fun fun Q => cancel_prime n hn s Q)
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,zsmul_eq_mul,a] using he

section Cover
variable {G : Type u} [Group G] [Fintype G]
def coveringCoeff (S : Finset (Subgroup G)) : Subgroup G →₀ ℤ :=
  Finsupp.single ⊤ 1 + Finsupp.single ⊥ ((S.card : ℤ) - 1) -
    ∑ H ∈ S, Finsupp.single H 1

set_option maxHeartbeats 760000 in
open scoped Classical in
lemma covering_relation (S : Finset (Subgroup G))
    (hc : ∀ g : G, g ≠ 1 → ∃! H, H ∈ S ∧ g ∈ H) :
    IsNormRelation (coveringCoeff S) := by
  change Finsupp.linearCombination ℤ normElement (coveringCoeff S) = 0
  simp only [coveringCoeff,map_add,map_sub,map_sum,Finsupp.linearCombination_single,one_smul]
  rw [sub_eq_zero]
  ext g
  simp only [MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.smul_apply,normElement_coeff,
    Subgroup.mem_top,if_true,Subgroup.mem_bot]
  simp only [zsmul_eq_mul]
  by_cases hg : g = 1
  · simp [hg]
  obtain ⟨H,⟨hH,hm⟩,hu⟩ := hc g hg
  rw [Finset.sum_eq_single_of_mem H hH (fun J hJ ne => if_neg fun h => ne (hu J ⟨hJ,h⟩))]
  simp [hm,hg]

set_option maxHeartbeats 760000 in
open scoped Classical in
lemma covering_card (S : Finset (Subgroup G))
    (hc : ∀ g : G, g ≠ 1 → ∃! H, H ∈ S ∧ g ∈ H) :
    ∑ H ∈ S, Nat.card H = Nat.card G - 1 + S.card := by
  have h (H : Subgroup G) :
      (∑ g : G, if g ∈ H then (1:ℕ) else 0) = Nat.card H := by
    rw [Finset.sum_boole,← Finset.card_subtype,Finset.subtype_univ,Finset.card_univ]
    exact (Nat.card_eq_fintype_card (α:=H)).symm
  have hh (g : G) (_ : g ∈ Finset.univ.erase (1:G)) (hg : g ≠ 1) :
      (∑ H ∈ S, if g ∈ H then (1:ℕ) else 0) = 1 := by
    obtain ⟨H,⟨hH,hm⟩,hu⟩ := hc g hg
    rw [Finset.sum_eq_single_of_mem H hH (fun J hJ ne => if_neg fun h => ne (hu J ⟨hJ,h⟩)),
      if_pos hm]
  simp_rw [← h]
  rw [Finset.sum_comm,← Finset.sum_erase_add _ _ (Finset.mem_univ (1:G)),
    Finset.sum_congr rfl (fun g hg => hh g hg (Finset.mem_erase.mp hg).1)]
  simp [Finset.card_erase_of_mem, Nat.card_eq_fintype_card]
end Cover

set_option maxHeartbeats 760000 in
lemma elog_cover (S : Finset (Subgroup 𝔊))
    (hc : ∀ g : 𝔊, g ≠ 1 → ∃! H, H ∈ S ∧ g ∈ H) {s : ℂ} (hs : 1 < s.re) :
    (Nat.card 𝔊 : ℂ) * elog K s + ((S.card : ℂ)-1) * elog L s =
      ∑ H ∈ S, (Nat.card H : ℂ) * ℒ[H] s := by
  have hh := elog_norm _ (covering_relation S hc) hs
  have hl : ℒ[(⊥ : Subgroup 𝔊)] s = elog L s := by
    rw [fixedField_bot]
    exact elog_eq (topEquiv (F:=K) (E:=L)).toRingEquiv s
  have hk : ℒ[(⊤ : Subgroup 𝔊)] s = elog K s := by
    rw [IsGalois.fixedField_top]
    exact elog_eq (botEquiv (F:=K) (E:=L)).toRingEquiv s
  simpa only [coveringCoeff,map_add,map_sub,map_sum,Finsupp.linearCombination_single,
    one_smul,Subgroup.card_top,Subgroup.card_bot,hl,hk,zsmul_eq_mul,Int.cast_sub,
    Int.cast_natCast,Int.cast_one,Nat.cast_one,one_mul,sub_eq_zero] using hh

section Meta
variable {G : Type u} [Group G] [Fintype G] {p q : ℕ}

lemma prime_order_in (H : Subgroup G) (hq : q.Prime) (hH : Nat.card H = q)
    {g : G} (hg : g ≠ 1) (hm : g ∈ H) : orderOf g = q := by
  have ht := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hm)
  rw [Nat.card_zpowers,hH] at ht
  exact ((Nat.dvd_prime hq).mp ht).resolve_left (mt orderOf_eq_one_iff.mp hg)

set_option maxHeartbeats 760000 in
lemma order_outside (hp : p.Prime) (hq : q.Prime) (ha : ¬ IsMulCommutative G)
    (hn : Nat.card G = p * q) (C : Subgroup G) (hC : Nat.card C = p) [C.Normal]
    {g : G} (hg : g ∉ C) : orderOf g = q := by
  have h := C.card_mul_index
  rw [hC,hn,Subgroup.index_eq_card] at h
  have hqg := Nat.eq_of_mul_eq_mul_left hp.pos h
  have h1 : QuotientGroup.mk' C g ≠ 1 := mt (QuotientGroup.eq_one_iff g).mp hg
  have ht := orderOf_dvd_natCard (QuotientGroup.mk' C g)
  rw [hqg] at ht
  have hd := orderOf_map_dvd (QuotientGroup.mk' C) g
  rw [((Nat.dvd_prime hq).mp ht).resolve_left (mt orderOf_eq_one_iff.mp h1)] at hd
  obtain ⟨m,hm⟩ := hd
  have ht' := orderOf_dvd_natCard g
  rw [hm,hn,mul_comm p] at ht'
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left hq.pos ht') with rfl|he
  · simpa using hm
  · haveI := isCyclic_of_orderOf_eq_card g (by rw [hm,he,hn,mul_comm])
    exact (ha IsCyclic.isMulCommutative).elim

set_option maxHeartbeats 760000 in
open scoped Classical in
lemma meta_cover (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (ha : ¬ IsMulCommutative G)
    (hn : Nat.card G = p * q) (C : Subgroup G) (hC : Nat.card C = p) [C.Normal]
    (g : G) (hg : g ≠ 1) :
    ∃! H, H ∈ insert C (subgroupsOfOrder G q) ∧ g ∈ H := by
  by_cases h : g ∈ C
  · refine ⟨C,⟨Finset.mem_insert_self _ _,h⟩,fun J hj => ?_⟩
    rcases Finset.mem_insert.mp hj.1 with hjc|hj'
    · exact hjc
    · exact (hne ((prime_order_in C hp hC hg h).symm.trans
        (prime_order_in J hq ((mem_subgroupsOfOrder q J).mp hj') hg hj.2))).elim
  have he : Nat.card (Subgroup.zpowers g) = q := by
    rw [Nat.card_zpowers,order_outside hp hq ha hn C hC h]
  refine ⟨Subgroup.zpowers g,⟨Finset.mem_insert_of_mem ((mem_subgroupsOfOrder _ _).mpr he),
    Subgroup.mem_zpowers g⟩,fun J hj => ?_⟩
  rcases Finset.mem_insert.mp hj.1 with rfl|hj'
  · exact (h hj.2).elim
  · exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hj.2)
      (((mem_subgroupsOfOrder q J).mp hj').trans he.symm).le).symm

set_option maxHeartbeats 760000 in
lemma meta_conj (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hn : Nat.card G = p * q) (D H : Subgroup G) (hD : Nat.card D = q) (hH : Nat.card H = q) :
    ∃ g : G, D.map (MulAut.conj g).toMonoidHom = H := by
  letI : Fact q.Prime := ⟨hq⟩
  have hh : q = q ^ (Nat.card G).factorization q := by
    rw [hn]
    simp [Nat.factorization_mul hp.ne_zero hq.ne_zero,hp.factorization,hq.factorization,
      hne.symm]
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G (Sylow.ofCard D (hD.trans hh))
    (Sylow.ofCard H (hH.trans hh))
  exact ⟨g,congrArg Sylow.toSubgroup hg⟩

set_option maxHeartbeats 760000 in
open scoped Classical in
lemma meta_card (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hn : Nat.card G = p * q) (C : Subgroup G) (hC : Nat.card C = p)
    (hc : ∀ g : G, g ≠ 1 → ∃! H, H ∈ insert C (subgroupsOfOrder G q) ∧ g ∈ H) :
    (subgroupsOfOrder G q).card = p := by
  have ht : C ∉ subgroupsOfOrder G q := by rwa [mem_subgroupsOfOrder,hC]
  have hh := covering_card _ hc
  rw [Finset.sum_insert ht,Finset.card_insert_of_notMem ht,hC,hn,Finset.sum_congr rfl
    (fun H h => (mem_subgroupsOfOrder q H).mp h),Finset.sum_const,smul_eq_mul] at hh
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq.one_lt)
  rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one]
  have := Nat.mul_pos hp.pos hq.pos
  omega
end Meta

set_option maxHeartbeats 760000 in
open scoped Classical in
lemma meta_log (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : ¬ IsMulCommutative 𝔊)
    (hn : Nat.card 𝔊 = p * q) (C D : Subgroup 𝔊) (hC : Nat.card C = p) (hD : Nat.card D = q)
    (hCn : C.Normal) {s : ℂ} (hs : 1 < s.re) :
    (q:ℂ) * elog K s = -elog L s + ℒ[C] s + (q:ℂ) * ℒ[D] s := by
  have hne : p ≠ q := by
    rintro rfl
    letI : Fact p.Prime := ⟨hp⟩
    exact ha (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=p) (by rw [hn,sq]))
  have hc := meta_cover hp hq hne ha hn C hC
  have hcount := meta_card hp hq hne hn C hC hc
  have hmem : C ∉ subgroupsOfOrder 𝔊 q := by rwa [mem_subgroupsOfOrder,hC]
  have he (H : Subgroup 𝔊) (hm : H ∈ subgroupsOfOrder 𝔊 q) :
      (Nat.card H : ℂ) * ℒ[H] s = (q:ℂ) * ℒ[D] s := by
    have hH := (mem_subgroupsOfOrder q H).mp hm
    obtain ⟨g,hg⟩ := meta_conj hp hq hne hn D H hD hH
    rw [hH,← hg,elog_conjugate]
  have hl := elog_cover _ hc hs
  rw [Finset.card_insert_of_notMem hmem,Finset.sum_insert hmem,Finset.sum_congr rfl he,
    Finset.sum_const,nsmul_eq_mul,hcount,hn,hC,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    add_sub_cancel_right] at hl
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
  linear_combination hl
end NumberField.NormZeta
