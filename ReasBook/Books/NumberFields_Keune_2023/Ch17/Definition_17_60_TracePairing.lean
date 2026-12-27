/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public noncomputable section
open Module Algebra
open scoped nonZeroDivisors Pointwise
namespace NumberField.Different
universe u v w x z
set_option backward.isDefEq.respectTransparency false

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
variable [Algebra.IsSeparable K L]
variable [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
variable [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
variable [Module.Finite R S] [Module.IsTorsionFree R S]

set_option maxHeartbeats 520000 in
open scoped Classical in
/-- A relation over a Dedekind domain can be made primitive at a
prescribed maximal ideal, without assuming that the coefficient ideal is principal. -/
lemma independent_lift (p : Ideal R) [p.IsMaximal] {ι : Type z} [Fintype ι]
    (b : ι → S) (hb : LinearIndependent (R ⧸ p)
      (fun i => Ideal.Quotient.mk (p.map (algebraMap R S)) (b i))) :
    LinearIndependent R b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let I := Ideal.span (Set.range c)
  have hm (j : ι) : c j ∈ I := Ideal.subset_span (Set.mem_range_self j)
  have hle : Ideal.span {c i} ≤ I :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hm i))
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have ex : ∃ t ∈ J, ∃ j, c j * t ∉ p * Ideal.span {c i} := by
    by_contra! bad
    have h : I * J ≤ p * Ideal.span {c i} := by
      unfold I
      conv_lhs => rhs; rw [← Ideal.span_eq J]
      rw [Ideal.span_mul_span']
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨_,⟨j,rfl⟩,t,ht,rfl⟩
      exact bad t ht j
    rw [← hJ] at h
    obtain ⟨r,hr,he⟩ := Ideal.mem_mul_span_singleton.mp (h (Ideal.subset_span (Set.mem_singleton _)))
    have hr1 := mul_right_cancel₀ hi (he.trans (one_mul (c i)).symm)
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsMaximal.ne_top inferInstance) (hr1 ▸ hr)
  obtain ⟨t,ht,j,hj⟩ := ex
  have hd (k : ι) : c i ∣ c k * t := by
    rw [← Ideal.mem_span_singleton,hJ]
    exact Ideal.mul_mem_mul (hm k) ht
  choose d hd using hd
  have hsum : ∑ k, d k • b k = 0 := by
    apply smul_right_injective S hi
    dsimp only
    rw [smul_zero, Finset.smul_sum]
    simp_rw [smul_smul, ← hd, mul_comm _ t, ← smul_smul, ← Finset.smul_sum,hc,smul_zero]
  have hz : ∑ k, Ideal.Quotient.mk p (d k) •
      Ideal.Quotient.mk (p.map (algebraMap R S)) (b k) = 0 := by
    simpa only [map_sum,map_zero,Algebra.smul_def,map_mul]
      using! congrArg (Ideal.Quotient.mk (p.map (algebraMap R S))) hsum
  apply hj
  rw [hd j, mul_comm (c i)]
  exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp
    (Fintype.linearIndependent_iff.mp hb _ hz j)) (Ideal.subset_span (Set.mem_singleton _))

set_option maxHeartbeats 520000 in
open Submodule in
lemma lift_mod_p (p : Ideal R) [p.IsMaximal] {ι : Type z} (b : ι → S)
    (hb : span (R ⧸ p) (Set.range (fun i => Ideal.Quotient.mk (p.map (algebraMap R S)) (b i))) = ⊤) :
    ∃ c ∉ p, ∀ x : S, c • x ∈ span R (Set.range b) := by
  let q := p.map (algebraMap R S)
  let f := (IsScalarTower.toAlgHom R S (S ⧸ q)).toLinearMap
  have h : (span R (Set.range b)).map f = ⊤ := by
    rw [map_span,← restrictScalars_span R (R ⧸ p) Ideal.Quotient.mk_surjective,
      ← Set.range_comp]
    exact (congrArg (Submodule.restrictScalars R) hb).trans (restrictScalars_top _ _ _)
  have hk : LinearMap.ker f = (q : Submodule S S).restrictScalars R := by
    ext
    simp [f, Ideal.Quotient.eq_zero_iff_mem]
  have hh : (⊤ : Submodule R S) ≤ span R (Set.range b) ⊔ p • (⊤ : Submodule R S) := by
    rw [Ideal.smul_top_eq_map,← hk,← comap_map_eq,h,Submodule.comap_top]
  obtain ⟨c,hc,hs⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.finite_def.mp (inferInstance : Module.Finite R S)) le_rfl hh
  refine ⟨c,fun hcp => ?_,fun x => hs ((mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x,Submodule.mem_top,rfl⟩)⟩
  exact (Ideal.ne_top_iff_one _).mp (Ideal.IsMaximal.ne_top inferInstance)
    (by simpa using p.sub_mem hcp hc)

attribute [local instance] Ideal.Quotient.field

set_option maxHeartbeats 520000 in
variable (R K L S) in
/-- Integral basis at the single prime p, with a common denominator away from p. -/
lemma local_frame (p : Ideal R) [p.IsMaximal] :
    ∃ (b : Basis (Fin (finrank K L)) K L) (c : R), c ∉ p ∧
      (∀ i, IsIntegral R (b i)) ∧
      ∀ x : S, c • algebraMap S L x ∈ Submodule.span R (Set.range b) := by
  letI := IsIntegralClosure.isLocalization R K L S
  let q := p.map (algebraMap R S)
  let n := finrank (R ⧸ p) (S ⧸ q)
  let f := Module.finBasis (R ⧸ p) (S ⧸ q)
  choose v hv using fun i : Fin n => Ideal.Quotient.mk_surjective (f i)
  have he : (fun i => Ideal.Quotient.mk q (v i)) = ⇑f := funext hv
  obtain ⟨c,hc,hspan⟩ := lift_mod_p p v (by rw [he]; exact f.span_eq)
  have li : LinearIndependent K (algebraMap S L ∘ v) :=
    (independent_lift p v (by rw [he]; exact f.linearIndependent)).localization_localization K R⁰ L
  let M := Submodule.span R (Set.range (algebraMap S L ∘ v))
  have hM (x : S) : c • algebraMap S L x ∈ M := by
    have hx := Submodule.mem_map_of_mem (f:=(IsScalarTower.toAlgHom R S L).toLinearMap) (hspan x)
    rwa [Submodule.map_span,← Set.range_comp,map_smul] at hx
  have htop : ⊤ ≤ Submodule.span K (Set.range (algebraMap S L ∘ v)) := by
    intro x _
    obtain ⟨⟨s,_,y,hy,rfl⟩, hs⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid S R⁰) x
    have hy' := mem_nonZeroDivisors_iff_ne_zero.mp hy
    change x * algebraMap S L (algebraMap R S y) = algebraMap S L s at hs
    rw [← IsScalarTower.algebraMap_apply, mul_comm, ← Algebra.smul_def] at hs
    have hc0 : c ≠ 0 := fun e => hc (e.symm ▸ p.zero_mem)
    have hunit : IsUnit (algebraMap R K (c*y)) :=
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
        (mul_ne_zero hc0 hy'))
    rw [← Submodule.smul_mem_iff_of_isUnit _ hunit,algebraMap_smul,mul_smul,hs]
    exact Submodule.span_le_restrictScalars R K _ (hM s)
  let b := Basis.mk li htop
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  refine ⟨b.reindex e,c,hc,fun i => ?_,fun x => ?_⟩
  · rw [Basis.reindex_apply,Basis.mk_apply]
    exact (IsIntegralClosure.isIntegral_iff (A:=S)).mpr ⟨_,rfl⟩
  · rw [Basis.coe_reindex,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    simpa only [b,Basis.coe_mk] using hM x

section
variable {ι : Type z} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 520000 in
lemma pair_det (b : Basis ι K L) (y : L) :
    (Matrix.of fun i j => Algebra.trace K L ((y * b j) * b i)).det =
      Algebra.discr K b * Algebra.norm K y := by
  have h : (Matrix.of fun i j => Algebra.trace K L ((y * b j) * b i)) =
      traceMatrix K b * leftMulMatrix b y := by
    ext i j
    have h := congrFun (traceMatrix_of_basis_mulVec b (y * b j)) i
    simp only [Matrix.of_apply,Matrix.mul_apply,leftMulMatrix_eq_repr_mul]
    exact h.symm
  rw [h,Matrix.det_mul,Algebra.norm_eq_matrix_det b,Algebra.discr_def]

local notation "dualB" => LinearMap.BilinForm.dualBasis (traceForm K L) (traceForm_nondegenerate K L)

set_option maxHeartbeats 520000 in
lemma trace_dual_discr (b : Basis ι K L) :
    Algebra.discr K (dualB b) * Algebra.discr K b = 1 := by
  let d := dualB b
  let M := b.toMatrix d
  have h : traceMatrix K b * M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    have h := congrFun (traceMatrix_of_basis_mulVec b (d j)) i
    exact h.trans (LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate K L) b j i)
  have he : ⇑d = Matrix.vecMul b (M.map (algebraMap K L)) := by
    funext j
    change d j = ∑ i, b i * algebraMap K L (b.repr (d j) i)
    simpa only [Algebra.smul_def,mul_comm] using (b.sum_repr (d j)).symm
  have hm : Algebra.discr K b * M.det = 1 := by
    rw [Algebra.discr_def,← Matrix.det_mul,h,Matrix.det_one]
  change Algebra.discr K d * _ = _
  rw [he,Algebra.discr_of_matrix_vecMul,show M.det ^ 2 * Algebra.discr K b *
    Algebra.discr K b = (Algebra.discr K b * M.det)^2 by ring, hm,one_pow]
end

set_option maxHeartbeats 520000 in
variable (R) in
lemma trace_det_mem {ι : Type z} [Fintype ι] [DecidableEq ι] (b : Basis ι K L) (y : L)
    (h : ∀ i j, Algebra.trace K L ((y * b j) * b i) ∈ (algebraMap R K).range) :
    Algebra.discr K b * Algebra.norm K y ∈ (algebraMap R K).range := by
  choose d hd using h
  let M := Matrix.of d
  refine ⟨M.det,?_⟩
  rw [RingHom.map_det,← pair_det]
  congr 1
  ext i j
  exact hd i j

variable (R K L S) in
include K L in
lemma different_nezero : differentIdeal R S ≠ ⊥ := by
  have hn : (differentIdeal R S : FractionalIdeal S⁰ L) ≠ 0 := by
    rw [coeIdeal_differentIdeal R K L S]
    simp
  intro h
  exact hn (by rw [h,FractionalIdeal.coeIdeal_bot])

set_option maxHeartbeats 520000 in
variable (R K L S) in
lemma discr_le_norm :
    Ideal.discriminant R K L ≤ Ideal.relNorm R (differentIdeal R S) := by
  let D := differentIdeal R S
  obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (different_nezero R K L S)
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (show Ideal.span {a} ≤ D from
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
  have hJ0 : J ≠ ⊥ := by
    intro h
    rw [h,Ideal.mul_bot] at hJ
    exact ha0 (Ideal.span_singleton_eq_bot.mp hJ)
  have hN : Ideal.relNorm R J ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp hJ0
  rw [← Ideal.dvd_iff_le,← mul_dvd_mul_iff_right hN,Ideal.dvd_iff_le,
    ← map_mul, ← hJ, Ideal.relNorm_singleton,Ideal.relNorm_apply]
  unfold Ideal.discriminant
  rw [Ideal.span_mul_span',Ideal.span_le]
  rintro _ ⟨r,⟨b,hb,hr⟩,_,⟨x,hx,rfl⟩,rfl⟩
  let y := algebraMap S L x / algebraMap S L a
  have haL : algebraMap S L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr ha0
  have hy : y ∈ FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L) := by
    have hn : (D : FractionalIdeal S⁰ L) ≠ 0 := by
      rw [Ne,← FractionalIdeal.coeIdeal_bot,FractionalIdeal.coeIdeal_inj]
      exact different_nezero R K L S
    rw [show FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L) = (D : FractionalIdeal S⁰ L)⁻¹ by
      unfold D
      rw [coeIdeal_differentIdeal R K L S,inv_inv]]
    apply (FractionalIdeal.mem_inv_iff hn).mpr
    intro z hz
    obtain ⟨w,hw,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (show w * x ∈ Ideal.span {a} from
      hJ.symm ▸ Ideal.mul_mem_mul hw hx)
    apply (FractionalIdeal.mem_one_iff _).mpr
    refine ⟨t,?_⟩
    unfold y
    rw [div_mul_eq_mul_div,eq_div_iff haL,← map_mul,← map_mul,mul_comm t,← ht,mul_comm]
  have hi : Algebra.discr K b * Algebra.norm K y ∈ (algebraMap R K).range := by
    refine trace_det_mem R b y fun i j => ?_
    rw [mul_assoc]
    exact (FractionalIdeal.mem_dual (show (1 : FractionalIdeal S⁰ L) ≠ 0 from one_ne_zero)).mp hy _ <| by
      exact (FractionalIdeal.mem_one_iff _).mpr
        ((IsIntegralClosure.isIntegral_iff (A:=S)).mp ((hb j).mul (hb i)))
  obtain ⟨t,ht⟩ := hi
  refine Ideal.mem_span_singleton.mpr ⟨t,?_⟩
  apply IsFractionRing.injective R K
  rw [map_mul,map_mul,hr,ht,Algebra.algebraMap_intNorm (L:=L),Algebra.algebraMap_intNorm (L:=L)]
  unfold y
  rw [mul_left_comm, ← map_mul, mul_div_cancel₀ _ haL]

set_option maxHeartbeats 520000 in
lemma mem_of_local_multiples {A : Type*} [CommRing A] {I : Ideal A} {x : A}
    (h : ∀ p : Ideal A, p.IsMaximal → ∃ t ∉ p, t * x ∈ I) : x ∈ I := by
  let J := Submodule.colon I (↑(Ideal.span {x}) : Set A)
  by_cases e : J = ⊤
  · have : (1 : A) ∈ J := by simp [e]
    simpa using Ideal.mem_colon_span_singleton.mp this
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal J e
  obtain ⟨t,ht,hm⟩ := h p hp
  exact (ht (hle (Ideal.mem_colon_span_singleton.mpr hm))).elim

local notation "dualB" => LinearMap.BilinForm.dualBasis (traceForm K L) (traceForm_nondegenerate K L)

set_option maxHeartbeats 520000 in
variable (R S) in
lemma dual_local_integral {ι : Type z} [Fintype ι] [DecidableEq ι] (b : Basis ι K L)
    (c : R) (h : ∀ x : S, c • algebraMap S L x ∈ Submodule.span R (Set.range b)) (i : ι) :
    c • dualB b i ∈ FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L) := by
  refine (FractionalIdeal.mem_dual (show (1 : FractionalIdeal S⁰ L) ≠ 0 from one_ne_zero)).mpr ?_
  intro z hz
  obtain ⟨x,rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (h x)
  rw [traceForm_apply,smul_mul_assoc,← mul_smul_comm,← ha,← traceForm_apply, map_sum]
  refine ⟨a i,?_⟩
  simp_rw [← IsScalarTower.algebraMap_smul K (a _) _, map_smul,
    LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul]
  simp

set_option maxHeartbeats 520000 in
variable (R K L S) in
lemma norm_le_discr :
    Ideal.relNorm R (differentIdeal R S) ≤ Ideal.discriminant R K L := by
  rw [Ideal.relNorm_apply,Ideal.span_le]
  rintro _ ⟨x,hx,rfl⟩
  apply mem_of_local_multiples
  intro p hp
  obtain ⟨b,c,hc,hb,hs⟩ := local_frame R K L S p
  have hd : Algebra.discr K b ∈ (algebraMap R K).range := by
    simpa only [map_one,mul_one] using trace_det_mem R b 1 (fun i j => by
      rw [one_mul]
      exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace ((hb j).mul (hb i))))
  obtain ⟨r,hr⟩ := hd
  have hrd : r ∈ Ideal.discriminant R K L := Ideal.subset_span ⟨b,hb,hr⟩
  let d := dualB b
  let y := (c*c) • algebraMap S L x
  have hx' : algebraMap S L x ∈ (FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L))⁻¹ := by
    rw [← coeIdeal_differentIdeal R K L S]
    exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨x,hx,rfl⟩
  have ht : Algebra.discr K d * Algebra.norm K y ∈ (algebraMap R K).range := by
    refine trace_det_mem R d y fun i j => ?_
    have h1 := (FractionalIdeal.mem_inv_iff
      (FractionalIdeal.dual_ne_zero R K (show (1 : FractionalIdeal S⁰ L) ≠ 0 from one_ne_zero))).mp hx' _ (dual_local_integral R S b c hs i)
    have h2 := (FractionalIdeal.mem_dual (show (1 : FractionalIdeal S⁰ L) ≠ 0 from one_ne_zero)).mp (dual_local_integral R S b c hs j) _ h1
    rw [traceForm_apply] at h2
    change Algebra.trace K L ((y * dualB b j) * dualB b i) ∈ _
    unfold y
    simp only [Algebra.smul_def,map_mul] at h2 ⊢
    convert h2 using 2
    ring
  obtain ⟨t,ht⟩ := ht
  refine ⟨(c*c)^finrank K L,fun h => ?_,?_⟩
  · exact hc ((hp.isPrime.mem_or_mem ((hp.isPrime.pow_mem_iff_mem _
      finrank_pos).mp h)).elim id id)
  have he : (c*c)^finrank K L * Algebra.intNorm R S x = t * r := by
    apply IsFractionRing.injective R K
    rw [map_mul,map_mul,hr,ht,Algebra.algebraMap_intNorm (L:=L),
      mul_right_comm,trace_dual_discr,one_mul]
    unfold y
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R K L,map_mul,
      Algebra.norm_algebraMap,map_pow]
  rw [he]
  exact Ideal.mul_mem_left _ _ hrd

end NumberField.Different
