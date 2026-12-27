/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Exercise_14_40_LocalNorm
public import Mathlib.RingTheory.Norm.Transitivity
public import NumberFields_Keune_2023.Ch10.Theorem_10_112
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # Lemma 14.2 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField Pointwise BigOperators
open IsDedekindDomain

namespace NumberField

open InfinitePlace

universe u

/-- A product over the full group is a norm for every subgroup, using a transversal. -/
theorem exists_prod_subgroup_action_eq_prod {G M : Type*} [Group G] [Fintype G]
    [CommMonoid M] [MulDistribMulAction G M] (H : Subgroup G) [Fintype H] (a : M) :
    ∃ b : M, ∏ h : H, (h : G) • b = ∏ g : G, g • a := by
  classical
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  let rep : G ⧸ H → G := Quotient.out
  have hrep (q : G ⧸ H) : (rep q : G ⧸ H) = q := Quotient.out_eq q
  let f : H × (G ⧸ H) → G := fun x => (x.1 : G) * (rep x.2)⁻¹
  have hclass (x : H × (G ⧸ H)) : (((f x)⁻¹ : G) : G ⧸ H) = x.2 := by
    rw [← hrep x.2, QuotientGroup.eq]
    simp [f, mul_assoc]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨h,q⟩ ⟨h',q'⟩ he
      have heq : q = q' := (hclass (h,q)).symm.trans
        ((congrArg (fun x : G => ((x⁻¹ : G) : G ⧸ H)) he).trans (hclass (h',q')))
      subst q'
      have hh : (h : G) = (h' : G) := mul_right_cancel he
      exact Prod.ext (Subtype.ext hh) rfl
    · intro g
      let q : G ⧸ H := (g⁻¹ : G)
      have h : g * rep q ∈ H := by
        have hq : ((g⁻¹ : G) : G ⧸ H) = rep q := (hrep q).symm
        simpa only [QuotientGroup.eq, inv_inv] using hq
      exact ⟨(⟨g * rep q,h⟩,q), by simp [f,mul_assoc]⟩
  refine ⟨∏ q : G ⧸ H, (rep q)⁻¹ • a, ?_⟩
  simp only [Finset.smul_prod', smul_smul]
  rw [← Fintype.prod_prod_type']
  exact (Equiv.ofBijective f hf).prod_comp (fun g => g • a)

/-- A global norm is the local norm of an element of the global field, viewed
in the completion at a finite prime above p. -/
theorem exists_global_element_with_local_norm
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    [FiniteDimensional (p.adicCompletion K) (q.adicCompletion L)] (a : L) :
    ∃ b : L,
      Algebra.norm (p.adicCompletion K) (algebraMap L (q.adicCompletion L) b) =
        algebraMap K (p.adicCompletion K) (Algebra.norm K a) := by
  classical
  letI := HeightOneSpectrum.isGalois_adicCompletion_of_dense (K := K) (L := L) p q
  obtain ⟨e,he⟩ := HeightOneSpectrum.exists_galoisEquiv_decompositionGroup p q
  let H := MulAction.stabilizer Gal(L/K) q.asIdeal
  obtain ⟨b,hb⟩ := exists_prod_subgroup_action_eq_prod H a
  refine ⟨b, ?_⟩
  apply (algebraMap (p.adicCompletion K) (q.adicCompletion L)).injective
  rw [Algebra.norm_eq_prod_automorphisms, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply K L (q.adicCompletion L), Algebra.norm_eq_prod_automorphisms]
  have hh : (∏ σ : Gal(q.adicCompletion L / p.adicCompletion K),
      σ (algebraMap L (q.adicCompletion L) b)) =
      ∏ h : H, algebraMap L (q.adicCompletion L) ((h : Gal(L/K)) b) := by
    apply Fintype.prod_equiv e
    exact fun σ => (he σ b).symm
  rw [hh, ← map_prod]
  exact congrArg (algebraMap L (q.adicCompletion L)) hb

/-- At an infinite place, the witness can likewise be taken in the global field.
The zero input has the zero witness, so the statement uses nonzero elements. -/
theorem exists_global_unit_with_infinite_local_norm
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (a : Lˣ) :
    ∃ b : Lˣ, InfinitePlace.localNorm v w (Units.map (algebraMap L w.Completion) b) =
      Units.map (algebraMap K v.Completion) (Units.map (Algebra.norm K) a) := by
  classical
  let n : Kˣ := Units.map (Algebra.norm K) a
  let nb : Lˣ := Units.map (algebraMap K L) n
  by_cases hv : v.IsReal
  · have hc : w.embedding.comp (algebraMap K L) = v.embedding := by
      have he := LiesOver.comap_eq w v
      have hr : (w.comap (algebraMap K L)).IsReal := he.symm ▸ hv
      have h := comap_embedding_of_isReal (algebraMap K L) hr
      rw [he] at h
      exact h.symm
    by_cases hw : w.IsReal
    · refine ⟨nb,?_⟩
      rw [localNorm_of_isReal_of_isReal v w hv hw]
      apply Units.ext
      apply (Completion.ringEquivRealOfIsReal hv).injective
      change (Completion.ringEquivRealOfIsReal hv) ((Completion.ringEquivRealOfIsReal hv).symm
        ((Completion.ringEquivRealOfIsReal hw) (algebraMap L w.Completion (algebraMap K L (n : K))))) =
        (Completion.ringEquivRealOfIsReal hv) (algebraMap K v.Completion (n : K))
      rw [RingEquiv.apply_symm_apply]
      change Completion.extensionEmbeddingOfIsReal hw
          (↑((WithAbs.equiv w.1).symm (algebraMap K L (n : K))) : w.Completion) =
        Completion.extensionEmbeddingOfIsReal hv (↑((WithAbs.equiv v.1).symm (n : K)) : v.Completion)
      rw [Completion.extensionEmbeddingOfIsReal_coe,Completion.extensionEmbeddingOfIsReal_coe,
        (WithAbs.equiv w.1).apply_symm_apply,(WithAbs.equiv v.1).apply_symm_apply]
      apply Complex.ofReal_injective
      rw [embedding_of_isReal_apply,embedding_of_isReal_apply]
      exact RingHom.congr_fun hc _
    · have hw' := not_isReal_iff_isComplex.mp hw
      letI : Algebra K ℂ := v.embedding.toAlgebra
      letI : Algebra L ℂ := w.embedding.toAlgebra
      letI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq
        (fun x => (RingHom.congr_fun hc x).symm)
      let conjHom : ℂ →ₐ[K] ℂ := { starRingEnd ℂ with
        commutes' := fun x => by
          change star (v.embedding x) = v.embedding x
          rw [← embedding_of_isReal_apply hv x]
          exact Complex.conj_ofReal _ }
      let c : Gal(L/K) := conjHom.restrictNormal' L
      have hconj (x : L) : w.embedding (c x) = star (w.embedding x) :=
        conjHom.restrictNormal_commutes L x
      have hc2 : c ^ 2 = 1 := by
        apply AlgEquiv.ext
        intro x
        apply w.embedding.injective
        change w.embedding (c (c x)) = w.embedding x
        rw [hconj,hconj,star_star]
      have hc1 : c ≠ 1 := by
        intro he
        apply hw
        apply InfinitePlace.isReal_iff.mpr
        apply ComplexEmbedding.isReal_iff.mpr
        ext x
        have h := hconj x
        rw [he] at h
        exact h.symm
      have ho : orderOf c = 2 := orderOf_eq_prime hc2 hc1
      let H := Subgroup.zpowers c
      have hH : Nat.card H = 2 := (Nat.card_zpowers c).trans ho
      let j : H := ⟨c, Subgroup.mem_zpowers c⟩
      have hj : j ≠ 1 := fun h => hc1 (congrArg Subtype.val h)
      have hu : (Finset.univ : Finset H) = {1,j} := by
        apply Eq.symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hH]
        simp [Ne.symm hj]
      obtain ⟨b,hb⟩ := exists_prod_subgroup_action_eq_prod H (a : L)
      rw [hu,Finset.prod_insert (by simpa using hj.symm),Finset.prod_singleton] at hb
      change b * c b = ∏ σ : Gal(L/K), σ (a : L) at hb
      rw [← Algebra.norm_eq_prod_automorphisms] at hb
      have hb0 : b ≠ 0 := by
        intro he
        rw [he,zero_mul] at hb
        exact (Algebra.norm_ne_zero_iff.mpr a.ne_zero) ((algebraMap K L).injective (hb.symm.trans (map_zero _).symm))
      refine ⟨Units.mk0 b hb0,?_⟩
      rw [localNorm_of_isReal_of_isComplex v w hv hw']
      apply Units.ext
      apply (Completion.ringEquivRealOfIsReal hv).injective
      change (Completion.ringEquivRealOfIsReal hv) ((Completion.ringEquivRealOfIsReal hv).symm
        (Complex.normSq ((Completion.ringEquivComplexOfIsComplex hw') (algebraMap L w.Completion b)))) =
        (Completion.ringEquivRealOfIsReal hv) (algebraMap K v.Completion (n : K))
      rw [RingEquiv.apply_symm_apply]
      change Complex.normSq (Completion.extensionEmbedding w
          (↑((WithAbs.equiv w.1).symm b) : w.Completion)) =
        Completion.extensionEmbeddingOfIsReal hv (↑((WithAbs.equiv v.1).symm (n : K)) : v.Completion)
      rw [Completion.extensionEmbedding_coe,Completion.extensionEmbeddingOfIsReal_coe,
        (WithAbs.equiv w.1).apply_symm_apply,(WithAbs.equiv v.1).apply_symm_apply]
      apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self, embedding_of_isReal_apply]
      change star (w.embedding b) * w.embedding b = v.embedding (Algebra.norm K (a : L))
      rw [← hconj, ← map_mul, mul_comm (c b), hb]
      exact RingHom.congr_fun hc _
  · have hv' := not_isReal_iff_isComplex.mp hv
    have hw := LiesOver.isComplex_of_isComplex_under w hv'
    refine ⟨nb,?_⟩
    rw [localNorm_of_isComplex v w hv' hw]
    apply Units.ext
    apply (complexCompletionEquiv v w hv' hw).injective
    change (complexCompletionEquiv v w hv' hw) ((complexCompletionEquiv v w hv' hw).symm
        (algebraMap L w.Completion (algebraMap K L (n : K)))) =
      (complexCompletionEquiv v w hv' hw) (algebraMap K v.Completion (n : K))
    rw [RingEquiv.apply_symm_apply]
    change algebraMap L w.Completion (algebraMap K L (n : K)) =
      LiesOver.completionMap (v := v) (w := w) (algebraMap K v.Completion (n : K))
    change (↑((WithAbs.equiv w.1).symm (algebraMap K L (n : K))) : w.Completion) =
      LiesOver.completionMap (v := v) (w := w) (↑((WithAbs.equiv v.1).symm (n : K)) : v.Completion)
    rw [LiesOver.completionMap_coe]
    rfl

end NumberField
