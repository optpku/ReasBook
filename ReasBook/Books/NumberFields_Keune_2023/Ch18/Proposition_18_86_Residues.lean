/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_68
public import NumberFields_Keune_2023.Ch18.Theorem_18_78
public import NumberFields_Keune_2023.Ch18.Proposition_18_74
public import NumberFields_Keune_2023.Ch18.Proposition_18_86_ClassNumberRegulator
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public noncomputable section
open scoped NumberField Real Topology
open Module IntermediateField Filter
namespace NumberField.ClassRelation
open InfinitePlace NormZeta Units
universe u
set_option backward.isDefEq.respectTransparency false

open ComplexEmbedding
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]
local notation "𝔊" => Gal(L/K)
local notation "F[" U "]" => (fixedField U)

def archLog (E : Type u) [Field E] [NumberField E] : ℝ :=
  nrRealPlaces E * Real.log 2 + nrComplexPlaces E * Real.log (2 * π) -
    Real.log (Int.natAbs (discr E)) / 2

set_option maxHeartbeats 740000 in
open scoped Classical in
lemma arch_eq {E F : Type u} [Field E] [Field F] [NumberField E] [NumberField F]
    (e : E ≃+* F) : archLog E = archLog F := by
  let b : (F →+* ℂ) ≃ (E →+* ℂ) := {
    toFun := fun f => f.comp e
    invFun := fun g => g.comp e.symm
    left_inv := fun f => RingHom.ext fun x => by simp
    right_inv := fun g => RingHom.ext fun x => by simp }
  have hb (f : F →+* ℂ) : ComplexEmbedding.IsReal f ↔ ComplexEmbedding.IsReal (b f) :=
    (ComplexEmbedding.isReal_comp_iff (f:=e)).symm
  have hr : nrRealPlaces F = nrRealPlaces E := by
    rw [← card_real_embeddings,← card_real_embeddings]
    exact Fintype.card_congr (b.subtypeEquiv hb)
  have hd := Fintype.card_congr b
  rw [Embeddings.card,Embeddings.card] at hd
  have hs : nrComplexPlaces F = nrComplexPlaces E := by
    have h := card_add_two_mul_card_eq_rank E
    have h' := card_add_two_mul_card_eq_rank F
    omega
  unfold archLog
  rw [hr,hs,discr_eq_discr_of_ringEquiv E e]

set_option maxHeartbeats 740000 in
lemma discr_log_zero (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) :
    (∑ H ∈ n.support, ((n H : ℝ) * (Nat.card H : ℝ)) *
      Real.log (Int.natAbs (discr F[H]))) = 0 := by
  have hr := normRelation_prod_absDiscr_zpow_eq_one_18_78 n hn
  have ht : (∏ H ∈ n.support, (Int.natAbs (discr F[H]) : ℝ) ^ (n H * (Nat.card H : ℤ))) = 1 := by
    simpa only [map_prod,map_zpow₀,map_natCast,map_one] using congrArg (algebraMap ℚ ℝ) hr
  have h := congrArg Real.log ht
  rw [Real.log_prod,Real.log_one] at h
  · simpa only [Real.log_zpow,Int.cast_mul,Int.cast_natCast] using h
  · intro H _
    exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero _)))

set_option maxHeartbeats 740000 in
lemma arch_zero (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) :
    Finsupp.linearCombination ℤ (fun U : Subgroup 𝔊 => (Nat.card U : ℝ) * archLog F[U]) n = 0 := by
  have hr : (∑ H ∈ n.support, ((n H : ℝ) * (Nat.card H : ℝ)) * (nrRealPlaces F[H] : ℝ)) = 0 := by
    exact_mod_cast normRelation_sum_nrRealPlaces_eq_zero n hn
  have hc : (∑ H ∈ n.support, ((n H : ℝ) * (Nat.card H : ℝ)) * (nrComplexPlaces F[H] : ℝ)) = 0 := by
    exact_mod_cast normRelation_sum_nrComplexPlaces_eq_zero n hn
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,zsmul_eq_mul,← mul_assoc,archLog,
    mul_sub,mul_add,← mul_div_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.sum_div,hr,hc,discr_log_zero n hn,zero_mul,zero_add,zero_div,sub_zero]

set_option maxHeartbeats 740000 in
lemma arch_conjugate (D : Subgroup 𝔊) (g : 𝔊) :
    archLog F[D.map (MulAut.conj g).toMonoidHom] = archLog F[D] := by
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
  exact (arch_eq e).symm

set_option maxHeartbeats 740000 in
open scoped Classical in
lemma arch_meta (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : ¬ IsMulCommutative 𝔊)
    (hn : Nat.card 𝔊 = p * q) (C D : Subgroup 𝔊) (hC : Nat.card C = p) (hD : Nat.card D = q)
    (hCn : C.Normal) :
    (q:ℝ) * archLog K = -archLog L + archLog F[C] + (q:ℝ) * archLog F[D] := by
  have hne : p ≠ q := by
    rintro rfl
    letI : Fact p.Prime := ⟨hp⟩
    exact ha (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=p) (by rw [hn,sq]))
  have hc := meta_cover hp hq hne ha hn C hC
  have hcount := meta_card hp hq hne hn C hC hc
  have hmem : C ∉ subgroupsOfOrder 𝔊 q := by rwa [mem_subgroupsOfOrder,hC]
  have he (H : Subgroup 𝔊) (hm : H ∈ subgroupsOfOrder 𝔊 q) :
      (Nat.card H : ℝ) * archLog F[H] = (q:ℝ) * archLog F[D] := by
    have hH := (mem_subgroupsOfOrder q H).mp hm
    obtain ⟨g,hg⟩ := meta_conj hp hq hne hn D H hD hH
    rw [hH,← hg,arch_conjugate]
  let S := insert C (subgroupsOfOrder 𝔊 q)
  have hl := arch_zero _ (covering_relation S hc)
  have hbot : archLog F[(⊥ : Subgroup 𝔊)] = archLog L := by
    rw [fixedField_bot]
    exact arch_eq (topEquiv (F:=K) (E:=L)).toRingEquiv
  have htop : archLog F[(⊤ : Subgroup 𝔊)] = archLog K := by
    rw [IsGalois.fixedField_top]
    exact arch_eq (botEquiv (F:=K) (E:=L)).toRingEquiv
  simp only [coveringCoeff,map_add,map_sub,map_sum,Finsupp.linearCombination_single,
    one_smul,Subgroup.card_top,Subgroup.card_bot,hbot,htop,zsmul_eq_mul,Int.cast_sub,
    Int.cast_natCast,Int.cast_one,Nat.cast_one,one_mul,sub_eq_zero,S] at hl
  rw [Finset.card_insert_of_notMem hmem,Finset.sum_insert hmem,Finset.sum_congr rfl he,
    Finset.sum_const,nsmul_eq_mul,hcount,hn,hC,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    add_sub_cancel_right] at hl
  apply mul_left_cancel₀ (show (p:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
  linear_combination hl

set_option maxHeartbeats 740000 in
lemma residue_meta (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : ¬ IsMulCommutative 𝔊)
    (hn : Nat.card 𝔊 = p * q) (C D : Subgroup 𝔊) (hC : Nat.card C = p) (hD : Nat.card D = q)
    (hCn : C.Normal) :
    dedekindZeta_residue L * dedekindZeta_residue K ^ q =
      dedekindZeta_residue F[C] * dedekindZeta_residue F[D] ^ q := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).mul
      ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).pow q))
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT F[C]).mul
      ((tendsto_sub_one_mul_dedekindZeta_nhdsGT F[D]).pow q)) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hz : dedekindZeta L (s:ℂ) ≠ 0 := by
    rw [← elog_exp L (s:=(s:ℂ)) hs]
    exact Complex.exp_ne_zero _
  have h := dedekindZeta_pow_eq_inv_mul_fixedField_pow p q hp hq ha hn C D hC hD hCn
    (s:=(s:ℂ)) hs
  rw [mul_assoc] at h
  have t := congrArg (dedekindZeta L (s:ℂ) * ·) h
  rw [← mul_assoc _ _ (_ * _),mul_inv_cancel₀ hz,one_mul] at t
  rw [mul_pow,mul_pow]
  linear_combination ((s:ℂ)-1) * ((s:ℂ)-1)^q * t

set_option maxHeartbeats 740000 in
lemma residue_log (E : Type u) [Field E] [NumberField E] :
    Real.log (dedekindZeta_residue E) =
    archLog E + Real.log (classNumberRegulator E) - Real.log (torsionOrder E) := by
  have hw : (0:ℝ) < torsionOrder E := Nat.cast_pos.mpr (torsionOrder_pos E)
  have hd : 0 < |(discr E:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E))
  have hc : (0:ℝ) < classNumber E := Nat.cast_pos.mpr (classNumber_pos E)
  have hr := regulator_pos E
  rw [dedekindZeta_residue_def,Real.log_div (by positivity) (by positivity),
    Real.log_mul (x:=(torsionOrder E:ℝ)) (by positivity) (by positivity),Real.log_sqrt hd.le]
  rw [classNumberRegulator_def]
  unfold archLog
  simp only [Real.log_mul (show (classNumber E : ℝ) ≠ 0 from hc.ne') hr.ne']
  rw [Real.log_mul (by positivity) hc.ne',Real.log_mul (by positivity) hr.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  ring

open scoped commutatorElement
set_option maxHeartbeats 740000 in
lemma root_order (E : Type u) [Field E] [NumberField E] :
    torsionOrder E = Nat.card {x : E // IsOfFinOrder x} := by
  let f : (𝓞 E)ˣ →* E := (algebraMap (𝓞 E) E).toMonoidHom.comp (_root_.Units.coeHom (𝓞 E))
  have hi : Function.Injective f :=
    fun x y h => _root_.Units.ext (RingOfIntegers.coe_injective h)
  have ht (x : (𝓞 E)ˣ) : x ∈ torsion E ↔ IsOfFinOrder (f x) := by
    rw [torsion,CommGroup.mem_torsion,isOfFinOrder_iff_pow_eq_one,isOfFinOrder_iff_pow_eq_one]
    exact exists_congr fun n => and_congr_right fun _ =>
      (by rw [← map_pow,← map_one f,hi.eq_iff])
  let b : torsion E → {x : E // IsOfFinOrder x} := fun z => ⟨f z.1,(ht _).mp z.2⟩
  refine Nat.card_congr (Equiv.ofBijective b ⟨fun x y h => Subtype.ext
    (hi (congrArg (fun z : {x : E // IsOfFinOrder x} => z.val) h)),?_⟩)
  rintro ⟨x,hx⟩
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  let z : 𝓞 E := ⟨x,IsIntegral.of_pow hn (by rw [he];exact isIntegral_one)⟩
  have hz : IsOfFinOrder z := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_pow,map_one]
    exact he
  obtain ⟨a,ha⟩ := hz.isUnit
  have e : f a = x := congrArg (algebraMap (𝓞 E) E) ha
  exact ⟨⟨a,(ht a).mpr (e.symm ▸ hx)⟩,Subtype.ext e⟩

set_option maxHeartbeats 740000 in
lemma order_eq_of_range {E F : Type u} [Field E] [Field F] [NumberField E] [NumberField F]
    (f : E →+* F) (h : ∀ x : F, IsOfFinOrder x → x ∈ Set.range f) :
    torsionOrder E = torsionOrder F := by
  have hf (x : E) : IsOfFinOrder (f x) ↔ IsOfFinOrder x := by
    rw [isOfFinOrder_iff_pow_eq_one,isOfFinOrder_iff_pow_eq_one]
    exact exists_congr fun n => and_congr_right fun _ =>
      (by rw [← map_pow,← map_one f,f.injective.eq_iff])
  rw [root_order E,root_order F]
  let g : {x : E // IsOfFinOrder x} → {x : F // IsOfFinOrder x} :=
    fun x => ⟨f x.1,(hf _).mpr x.2⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨fun x y he => Subtype.ext
    (f.injective (congrArg Subtype.val he)),?_⟩)
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := h x hx
  exact ⟨⟨y,(hf y).mp hx⟩,rfl⟩

lemma root_commute {x : L} (hx : IsOfFinOrder x) (σ τ : 𝔊) :
    σ (τ x) = τ (σ x) := by
  letI : NeZero (orderOf x) := ⟨hx.orderOf_pos.ne'⟩
  have he (g : 𝔊) : ∃ i, x ^ (i:ℕ) = g x := by
    obtain ⟨i,_,hi⟩ := (IsPrimitiveRoot.orderOf x).eq_pow_of_pow_eq_one
      (ξ:=g x) (by rw [← map_pow,pow_orderOf_eq_one,map_one])
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := he σ
  obtain ⟨j,hj⟩ := he τ
  rw [← hi,← hj,map_pow,map_pow,← hi,← hj,← pow_mul,← pow_mul,mul_comm]

set_option maxHeartbeats 740000 in
lemma derived_eq {G : Type*} [Group G] [Fintype G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ha : ¬ IsMulCommutative G) (hn : Nat.card G = p * q) (C : Subgroup G) (hC : Nat.card C = p)
    [C.Normal] : commutator G = C := by
  letI : Fact q.Prime := ⟨hq⟩
  have hh := C.card_mul_index
  rw [hC,hn,Subgroup.index_eq_card] at hh
  letI := isCyclic_of_prime_card (Nat.eq_of_mul_eq_mul_left hp.pos hh)
  have he : commutator G ≤ C := by
    rw [commutator_def,Subgroup.commutator_le]
    intro σ _ τ _
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' C ⁅σ,τ⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' _ _
  apply Subgroup.eq_of_le_of_card_ge he
  have h := Subgroup.card_dvd_of_le he
  rw [hC] at h ⊢
  exact (((Nat.dvd_prime hp).mp h).resolve_left fun e =>
    ha ((commutator_eq_bot_iff G).mp ((commutator G).eq_bot_of_card_eq e))).ge

lemma fixes_root (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : ¬ IsMulCommutative 𝔊)
    (hn : Nat.card 𝔊 = p * q) (C : Subgroup 𝔊) (hC : Nat.card C = p) (hCn : C.Normal)
    {x : L} (hx : IsOfFinOrder x) : C ≤ MulAction.stabilizer 𝔊 x := by
  rw [← derived_eq p q hp hq ha hn C hC,commutator_def,Subgroup.commutator_le]
  intro σ _ τ _
  change σ (τ (σ.symm (τ.symm x))) = x
  rw [root_commute hx σ.symm τ.symm,τ.apply_symm_apply,σ.apply_symm_apply]

set_option maxHeartbeats 740000 in
lemma root_meta (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : ¬ IsMulCommutative 𝔊)
    (hn : Nat.card 𝔊 = p * q) (C D : Subgroup 𝔊) (hC : Nat.card C = p) (hD : Nat.card D = q)
    (hCn : C.Normal) :
    torsionOrder F[C] = torsionOrder L ∧ torsionOrder K = torsionOrder F[D] := by
  have hne : p ≠ q := by
    rintro rfl
    letI : Fact p.Prime := ⟨hp⟩
    exact ha (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=p) (by rw [hn,sq]))
  constructor
  · apply order_eq_of_range (algebraMap F[C] L)
    intro x hx
    have he : x ∈ fixedField C := fun g => fixes_root p q hp hq ha hn C hC hCn hx g.2
    exact ⟨⟨x,he⟩,rfl⟩
  · apply order_eq_of_range (algebraMap K F[D])
    intro x hx
    have hy : IsOfFinOrder (x:L) := by
      obtain ⟨n,h,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,h,by
        change (algebraMap F[D] L x)^n = 1
        rw [← map_pow,e,map_one]⟩
    let S := MulAction.stabilizer 𝔊 (x:L)
    have hc : C ≤ S := fixes_root p q hp hq ha hn C hC hCn hy
    have hd : D ≤ S := fun g hg => x.2 (⟨g,hg⟩ : D)
    have ht : S = ⊤ := by
      apply S.eq_top_of_card_eq
      apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card S)
      rw [hn]
      exact ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
        (hC ▸ Subgroup.card_dvd_of_le hc) (hD ▸ Subgroup.card_dvd_of_le hd)
    have ht' : (x:L) ∈ fixedField (⊤ : Subgroup 𝔊) := fun g => (ht.ge (show g.val ∈ ⊤ from g.2))
    rw [IsGalois.fixedField_top,IntermediateField.mem_bot] at ht'
    obtain ⟨a,ha'⟩ := ht'
    exact ⟨a,Subtype.ext ha'⟩

set_option maxHeartbeats 740000 in
lemma meta_result (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : ¬ IsMulCommutative 𝔊)
    (hn : Nat.card 𝔊 = p * q) (C D : Subgroup 𝔊) (hC : Nat.card C = p) (hD : Nat.card D = q)
    (hCn : C.Normal) :
    classNumberRegulator L * classNumberRegulator K ^ q =
      classNumberRegulator F[C] * classNumberRegulator F[D] ^ q := by
  have h := congrArg Real.log (residue_meta p q hp hq ha hn C D hC hD hCn)
  have ht := arch_meta p q hp hq ha hn C D hC hD hCn
  obtain ⟨h1,h2⟩ := root_meta p q hp hq ha hn C D hC hD hCn
  rw [Real.log_mul (dedekindZeta_residue_ne_zero L)
      (pow_ne_zero _ (dedekindZeta_residue_ne_zero K)),
    Real.log_mul (dedekindZeta_residue_ne_zero F[C])
      (pow_ne_zero _ (dedekindZeta_residue_ne_zero F[D])),
    Real.log_pow,Real.log_pow,residue_log,residue_log,residue_log,residue_log,h1,h2] at h
  refine Real.log_injOn_pos
    (mul_pos (classNumberRegulator_pos L) (pow_pos (classNumberRegulator_pos K) q))
    (mul_pos (classNumberRegulator_pos F[C]) (pow_pos (classNumberRegulator_pos F[D]) q)) ?_
  rw [Real.log_mul (classNumberRegulator_pos L).ne' (pow_ne_zero _ (classNumberRegulator_pos K).ne'),
    Real.log_mul (classNumberRegulator_pos F[C]).ne' (pow_ne_zero _ (classNumberRegulator_pos F[D]).ne'),
    Real.log_pow,Real.log_pow]
  linear_combination h - ht
end NumberField.ClassRelation
