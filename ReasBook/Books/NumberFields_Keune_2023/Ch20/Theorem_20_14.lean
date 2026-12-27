/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_13
public import NumberFields_Keune_2023.Ch17.AdicCompletionLocalField
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-! # Theorem 20.8 · Keune, *Number Fields* -/

@[expose] public section

open scoped WithZero RestrictedProduct NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

/-- The fundamental parallelotope of the integer lattice, times the
finite integral adèles, gives one representative of each additive class. -/
theorem existsUnique_adele_fundamental_representative
    (c : AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :
    ∃! x : AdeleRing (𝓞 K) K,
      x ∈ SAdeleRingBase K ∅ ∧
      (∀ i, (mixedEmbedding.latticeBasis K).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) i ∈ Set.Ico (0 : ℝ) 1) ∧
      QuotientAddGroup.mk x = c := by
  classical
  let A := AdeleRing (𝓞 K) K
  let D := AdeleRing.principalSubgroup (𝓞 K) K
  let f := algebraMap K A
  let b := mixedEmbedding.latticeBasis K
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let w (x : A) := e x.1
  have wf (k : K) : w (f k) = mixedEmbedding K k := (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp (x := k)).symm
  have mint (a : 𝓞 K) : f (a : K) ∈ SAdeleRingBase K ∅ := by
    intro q _
    exact q.coe_mem_adicCompletionIntegers a
  obtain ⟨c₀,rfl⟩ := QuotientAddGroup.mk_surjective c
  have hc₀ := (AdeleRing.principalSubgroup_sup_SAdeleRingBase_empty_iff K c₀).mp
    (show c₀ ∈ D ⊔ (SAdeleRingBase K ∅).toAddSubgroup by
      rw [show D ⊔ (SAdeleRingBase K ∅).toAddSubgroup = ⊤ from AdeleRing.principalSubgroup_sup_SAdeleRingBase_empty K]
      trivial)
  obtain ⟨k,y,hy,hk⟩ := hc₀
  obtain ⟨v,hv,-⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (w y)
  obtain ⟨a,ha⟩ := (mixedEmbedding.mem_span_latticeBasis K).mp v.property
  change mixedEmbedding K (a : K) = (v : mixedEmbedding.mixedSpace K) at ha
  let x := f a + y
  have hx : x ∈ SAdeleRingBase K ∅ := (SAdeleRingBase K ∅).add_mem (mint a) hy
  have hwx : w x ∈ ZSpan.fundamentalDomain b := by
    change e ((f a).1 + y.1) ∈ _
    rw [map_add, show e (f a).1 = _ from wf a,ha]
    exact hv
  have hxc : (QuotientAddGroup.mk x : A ⧸ D) = QuotientAddGroup.mk c₀ := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨(a:K)-k, ?_⟩
    change f ((a : K)-k) = x - c₀
    dsimp only [x]
    rw [map_sub, ← hk]
    abel
  refine ⟨x,⟨hx,hwx,hxc⟩,?_⟩
  rintro z ⟨hz, hwz, hzc⟩
  obtain ⟨t,ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (hzc.trans hxc.symm)
  change f t = z - x at ht
  have hft : f t ∈ SAdeleRingBase K ∅ := ht ▸ (SAdeleRingBase K ∅).sub_mem hz hx
  have hti (q : HeightOneSpectrum (𝓞 K)) : q.valuation K t ≤ 1 := by
    rw [← q.valuedAdicCompletion_eq_valuation' t]
    exact hft q (by simp)
  obtain ⟨u,hu⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K t hti
  have hmm : mixedEmbedding K t ∈ Submodule.span ℤ (Set.range b) :=
    (mixedEmbedding.mem_span_latticeBasis K).mpr ⟨u,congrArg (mixedEmbedding K) hu⟩
  have hh : w z = mixedEmbedding K t + w x := by
    rw [← wf,ht]
    change e z.1 = e (z.1 - x.1) + e x.1
    rw [map_sub, sub_add_cancel]
  have heq : w z = w x := by
    calc
      w z = ZSpan.fract b (w z) := (ZSpan.fract_eq_self.mpr hwz).symm
      _ = ZSpan.fract b (w x) := by rw [hh,ZSpan.fract_zSpan_add b _ hmm]
      _ = w x := ZSpan.fract_eq_self.mpr hwx
  have ht0 : t = 0 := mixedEmbedding_injective K (by simpa [heq] using (eq_sub_of_add_eq hh.symm))
  apply sub_eq_zero.mp
  simpa [ht0] using ht.symm

/-- The additive quotient of the adèle ring by the principal adèles is compact. -/
theorem compactSpace_adeleRing_quotient :
    CompactSpace (AdeleRing (𝓞 K) K ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  classical
  let A := AdeleRing (𝓞 K) K
  let D := AdeleRing.principalSubgroup (𝓞 K) K
  let b := mixedEmbedding.latticeBasis K
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let e' : InfiniteAdeleRing K ≃ₜ mixedEmbedding.mixedSpace K :=
    (Homeomorph.piEquivPiSubtypeProd (fun v : InfinitePlace K => v.IsReal) (fun v => v.Completion)).trans
      (Homeomorph.prodCongr
        (Homeomorph.piCongrRight (fun ⟨_,hv⟩ => (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).toHomeomorph))
        ((Homeomorph.piCongrRight (fun v => (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp v.2)).toHomeomorph)).trans
          (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (Equiv.subtypeEquivRight (fun _ => InfinitePlace.not_isReal_iff_isComplex)))))
  have einv : Continuous e.symm := e'.symm.continuous
  let Q := HeightOneSpectrum (𝓞 K)
  let U (q : Q) := q.adicCompletionIntegers K
  let F (q : Q) := q.adicCompletion K
  letI (q : Q) : CompactSpace (U q) :=
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F q) (Γ₀ := ℤᵐ⁰)).mpr
        ⟨(Valued.isClosed_valuationSubring _).isComplete.completeSpace_coe,
          inferInstanceAs (IsDiscreteValuationRing (q.adicCompletionIntegers K)),
          Ramification.finite_adicCompletion_residueField q⟩
  let s : Set (mixedEmbedding.mixedSpace K) := closure (ZSpan.fundamentalDomain b)
  have hs : IsCompact s := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  let emb : (∀ q : Q, U q) → FiniteAdeleRing (𝓞 K) K :=
    RestrictedProduct.structureMap F (fun q => (U q : Set (F q))) Filter.cofinite
  have hemb : Continuous emb := (RestrictedProduct.isOpenEmbedding_structureMap
    (fun q : Q => Valued.isOpen_valuationSubring (F q))).continuous
  let out (z : mixedEmbedding.mixedSpace K × (∀ q : Q, U q)) : A ⧸ D :=
    QuotientAddGroup.mk ((e.symm z.1,emb z.2) : A)
  have hout : Continuous out := continuous_quotient_mk'.comp ((einv.comp continuous_fst).prodMk (hemb.comp continuous_snd))
  apply isCompact_univ_iff.mp
  have hc := (hs.prod (isCompact_univ (X := (∀ q : Q, U q)))).image hout
  convert! hc using 1
  symm
  apply Set.eq_univ_of_forall
  intro c
  obtain ⟨x,⟨hx,hw,hc⟩,_⟩ := existsUnique_adele_fundamental_representative K c
  refine ⟨(e x.1, fun q => ⟨x.2 q,hx q (by simp)⟩),⟨subset_closure hw,Set.mem_univ _⟩,?_⟩
  change QuotientAddGroup.mk ((e.symm (e x.1),_) : A) = c
  rw [e.symm_apply_apply]
  exact hc

end NumberField
