/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Proposition_10_110
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Valuation.RamificationGroup

@[expose] public section

noncomputable section

open scoped NumberField Pointwise

universe u

namespace NumberField.HeightOneSpectrum

section Compositum

variable {K L E F : Type*} [Field K] [Field L] [NontriviallyNormedField E] [CompleteSpace E]
    [Field F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    [Algebra K L] [Algebra K E] [Algebra K F] [Algebra L F] [Algebra E F]
    [IsScalarTower K L F] [IsScalarTower K E F]
    [ContinuousSMul E F] [FiniteDimensional K L]

include K in
/-- Base changing a finite Galois extension along a dense global embedding gives a Galois compositum. -/
theorem isGalois_of_dense_global_image [IsGalois K L] (hd : DenseRange (algebraMap L F)) :
    IsGalois E F := by
  letI := finiteDimensional_of_dense_global_image (K := K) (E := E) hd
  obtain ⟨f, hf, hsplit⟩ := IsGalois.is_separable_splitting_field K L
  let g := f.map (algebraMap K E)
  suffices g.IsSplittingField E F from IsGalois.of_separable_splitting_field (p := g) hf.map
  rw [isSplittingField_iff_intermediateField] at hsplit ⊢
  constructor
  · dsimp [g]
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact Polynomial.Splits.of_algHom hsplit.1 (IsScalarTower.toAlgHom K L F)
  · let T := IntermediateField.adjoin E (g.rootSet F)
    change T = ⊤
    let T₀ := (T.restrictScalars K).comap (IsScalarTower.toAlgHom K L F)
    have hm : IntermediateField.adjoin K (f.rootSet L) ≤ T₀ := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      change algebraMap L F x ∈ T
      apply IntermediateField.subset_adjoin
      have hx' := (Polynomial.mem_rootSet'.mp hx)
      rw [Polynomial.mem_rootSet']
      refine ⟨by simpa [g] using hx'.1, ?_⟩
      change Polynomial.aeval (IsScalarTower.toAlgHom K L F x) (f.map (algebraMap K E)) = 0
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, hx'.2, map_zero]
    rw [hsplit.2] at hm
    apply eq_top_iff.mpr
    intro y _
    refine hd.induction_on y (T.toSubalgebra.toSubmodule.closed_of_finiteDimensional) ?_
    exact fun x => hm (show x ∈ (⊤ : IntermediateField K L) from trivial)

end Compositum

section Dedekind
open WithZero
variable {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    [Algebra K L] [FiniteDimensional K L]
    (p : IsDedekindDomain.HeightOneSpectrum R) (q : IsDedekindDomain.HeightOneSpectrum S)
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]

/-- Every local automorphism is continuous for the prime-adic topology. -/
theorem continuous_adicCompletion_algEquiv (σ : Gal(q.adicCompletion L/p.adicCompletion K)) :
    Continuous σ := by
  letI := completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField (p.adicCompletion K) ℤᵐ⁰
  letI := finiteDimensional_of_dense_global_image (K := K) (E := p.adicCompletion K)
    (q.denseRange_algebraMap L)
  exact σ.toLinearMap.continuous_of_finiteDimensional

/-- The Galois property persists after completion above a prime. -/
theorem isGalois_adicCompletion_of_dense [IsGalois K L] :
    IsGalois (p.adicCompletion K) (q.adicCompletion L) := by
  letI := completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField (p.adicCompletion K) ℤᵐ⁰
  exact isGalois_of_dense_global_image (K := K) (E := p.adicCompletion K) (q.denseRange_algebraMap L)

variable [IsGalois K L]

/-- Restriction to the global normal subfield inside its completion. -/
noncomputable def adicRestriction :
    Gal(q.adicCompletion L / p.adicCompletion K) →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)

omit [FiniteDimensional K L] [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)] in
/-- Restriction commutes with the dense embedding of the global field. -/
theorem adicRestriction_commutes (σ : Gal(q.adicCompletion L/p.adicCompletion K)) (x : L) :
    algebraMap L (q.adicCompletion L) (adicRestriction p q σ x) =
      σ (algebraMap L (q.adicCompletion L) x) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L x

/-- A continuous local automorphism is determined by its restriction to the dense global field. -/
theorem adicRestriction_injective :
    Function.Injective (adicRestriction (K := K) (L := L) p q) := by
  intro σ τ h
  apply DFunLike.ext'
  apply (q.denseRange_algebraMap L).equalizer (continuous_adicCompletion_algEquiv p q σ)
    (continuous_adicCompletion_algEquiv p q τ)
  funext x
  exact (adicRestriction_commutes p q σ x).symm.trans <|
    (congrArg (fun g : Gal(L/K) => algebraMap L (q.adicCompletion L) (g x)) h).trans
      (adicRestriction_commutes p q τ x)

private theorem adicRestriction_preserves_small (σ : Gal(q.adicCompletion L/p.adicCompletion K))
    (x : L) (hx : q.valuation L x < 1) :
    q.valuation L (adicRestriction p q σ x) < 1 := by
  letI := completionRankOne (K := L) q
  letI := Valued.toNormedField (q.adicCompletion L) ℤᵐ⁰
  have h (z : L) : q.valuation L z < 1 ↔ ‖algebraMap L (q.adicCompletion L) z‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    exact (q.valuedAdicCompletion_eq_valuation' z).symm ▸ Iff.rfl
  rw [h, adicRestriction_commutes, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  have ht := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr ((h x).mp hx)
  simpa only [Function.comp_def, map_pow, map_zero] using
    ((continuous_adicCompletion_algEquiv p q σ).tendsto 0).comp ht

variable [Algebra R S] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
    [IsIntegralClosure S R L]

/-- Restriction lands in the stabilizer of the prime in the integral closure. -/
theorem adicRestriction_mem_stabilizer_image (σ : Gal(q.adicCompletion L/p.adicCompletion K)) :
    adicRestriction p q σ ∈ MulAction.stabilizer Gal(L/K)
      (algebraMap S L '' (q.asIdeal : Set S)) := by
  have hf (τ : Gal(q.adicCompletion L / p.adicCompletion K)) (x : L)
      (hx : x ∈ algebraMap S L '' (q.asIdeal : Set S)) :
      adicRestriction p q τ x ∈ algebraMap S L '' (q.asIdeal : Set S) := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hint : IsIntegral R (algebraMap S L z) :=
      IsIntegralClosure.isIntegral_iff (A := S) |>.mpr ⟨z, rfl⟩
    have himg := hint.map (((adicRestriction p q τ).restrictScalars R).toAlgHom)
    obtain ⟨w, hw⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp himg
    refine ⟨w, ?_, hw⟩
    change w ∈ q.asIdeal
    rw [← q.valuation_lt_one_iff_mem (K := L)]
    change q.valuation L (algebraMap S L w) < 1
    rw [hw]
    exact adicRestriction_preserves_small p q τ _ ((q.valuation_lt_one_iff_mem (K := L) _).mpr hz)
  apply MulAction.mem_stabilizer_set.mpr
  intro x
  constructor
  · intro hx
    have hback := hf σ⁻¹ _ hx
    change adicRestriction p q σ⁻¹ • (adicRestriction p q σ • x) ∈ _ at hback
    simpa only [map_inv, inv_smul_smul] using hback
  · exact hf σ x

private theorem decompositionGroupEquiv_of_extension
    (hext : ∀ g ∈ MulAction.stabilizer Gal(L/K) (algebraMap S L '' (q.asIdeal : Set S)),
        ∃ σ : Gal(q.adicCompletion L/p.adicCompletion K), ∀ x : L,
          algebraMap L (q.adicCompletion L) (g x) = σ (algebraMap L (q.adicCompletion L) x)) :
    ∃ Φ : Gal(q.adicCompletion L / p.adicCompletion K) ≃*
          MulAction.stabilizer Gal(L/K) (algebraMap S L '' (q.asIdeal : Set S)),
        ∀ (σ : Gal(q.adicCompletion L / p.adicCompletion K)) (x : L),
          algebraMap L (q.adicCompletion L) ((Φ σ : Gal(L/K)) x) =
            σ (algebraMap L (q.adicCompletion L) x) := by
  let H := MulAction.stabilizer Gal(L/K) (algebraMap S L '' (q.asIdeal : Set S))
  let res := (adicRestriction (K := K) (L := L) p q).codRestrict H
    (adicRestriction_mem_stabilizer_image p q)
  have hi : Function.Injective res := fun _ _ h =>
    adicRestriction_injective p q (congrArg Subtype.val h)
  have hs : Function.Surjective res := by
    intro g
    obtain ⟨σ, hσ⟩ := hext g g.property
    refine ⟨σ, Subtype.ext (AlgEquiv.ext fun x => (algebraMap L (q.adicCompletion L)).injective ?_)⟩
    exact (adicRestriction_commutes p q σ x).trans (hσ x).symm
  exact ⟨MulEquiv.ofBijective res ⟨hi, hs⟩, adicRestriction_commutes p q⟩

end Dedekind

/-- Embedding the ring of integers in its fraction field identifies the two stabilizers of a prime. -/
theorem stabilizer_primeImage_eq {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    MulAction.stabilizer Gal(L/K) (algebraMap (𝓞 L) L '' (q.asIdeal : Set _)) =
      MulAction.stabilizer Gal(L/K) q.asIdeal := by
  have heq (g : Gal(L/K)) :
      algebraMap (𝓞 L) L '' ((g • q.asIdeal : Ideal _) : Set _) =
        g • (algebraMap (𝓞 L) L '' (q.asIdeal : Set _)) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨g⁻¹ • a, Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp ha, rfl⟩
    · rintro ⟨a, ha, hag⟩
      refine ⟨g • a, Ideal.smul_mem_pointwise_smul _ _ _ ha, ?_⟩
      change g • algebraMap (𝓞 L) L a = x
      rw [hag, smul_inv_smul]
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← heq]
  exact ⟨fun h => SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h),
    fun h => congrArg (fun J : Ideal (𝓞 L) => algebraMap (𝓞 L) L '' (J : Set _)) h⟩

open IsDedekindDomain
open scoped WithZero

private theorem intValuation_congr_aut {S : Type*} [CommRing S] [IsDedekindDomain S]
    (q : HeightOneSpectrum S) (τ : S ≃+* S)
    (hτ : q.asIdeal.map τ.toRingHom = q.asIdeal) (x : S) :
    q.intValuation (τ x) = q.intValuation x := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  have hy : τ x ≠ 0 := (map_ne_zero_iff _ τ.injective).2 hx
  have hpow (n : ℕ) : τ x ∈ q.asIdeal ^ n ↔ x ∈ q.asIdeal ^ n := by
    have hmap : (q.asIdeal ^ n).map τ.toRingHom = q.asIdeal ^ n := by
      simp only [Ideal.map_pow, hτ]
    conv_lhs => rw [← hmap]
    exact Ideal.apply_mem_of_equiv_iff
  have hle (n : ℕ) : q.intValuation (τ x) ≤ WithZero.exp (-(n : ℤ)) ↔
      q.intValuation x ≤ WithZero.exp (-(n : ℤ)) := by
    simpa only [q.intValuation_le_pow_iff_mem] using hpow n
  rw [q.intValuation_eq_exp_neg_multiplicity hx, q.intValuation_eq_exp_neg_multiplicity hy] at *
  simp only [WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le] at hle
  congr 2
  exact_mod_cast le_antisymm ((hle _).1 le_rfl) ((hle _).2 le_rfl)

private theorem valuation_congr_fraction_aut {S L : Type*} [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L] (q : HeightOneSpectrum S)
    (σ : L ≃+* L) (τ : S ≃+* S) (hτ : q.asIdeal.map τ.toRingHom = q.asIdeal)
    (hστ : ∀ x, σ (algebraMap S L x) = algebraMap S L (τ x)) (x : L) :
    q.valuation L (σ x) = q.valuation L x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective S x
  simp only [map_div₀, hστ, q.valuation_of_algebraMap, intValuation_congr_aut q τ hτ]

private theorem continuous_withVal_aut {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰)
    (σ : L ≃+* L) (hσ : ∀ x, v (σ x) = v x) :
    Continuous (WithVal.congr v v σ) := by
  let f := WithVal.congr v v σ
  apply (uniformContinuous_of_continuousAt_zero f.toRingHom ?_).continuous
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  refine ⟨γ, fun x hx ↦ ?_⟩
  change (Valued.v.restrict (f x)) < _
  rwa [show Valued.v.restrict (f x) = Valued.v.restrict x from
    Valued.v.restrict_inj.mpr (hσ x.ofVal)]

private theorem exists_adicCompletion_ringEquiv {S L : Type*} [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L] (q : HeightOneSpectrum S)
    (σ : L ≃+* L) (hσ : ∀ x, q.valuation L (σ x) = q.valuation L x) :
    ∃ e : q.adicCompletion L ≃+* q.adicCompletion L, Continuous e ∧
      ∀ x : L, e (algebraMap L _ x) = algebraMap L _ (σ x) := by
  let v := q.valuation L
  let f := WithVal.congr v v σ
  have hf := continuous_withVal_aut v σ hσ
  have hi : Continuous f.symm := continuous_withVal_aut v σ.symm
    (fun x ↦ by simpa using (hσ (σ.symm x)).symm)
  let a := HeightOneSpectrum.adicCompletion.equiv L q
  let e := (a.trans (UniformSpace.Completion.mapRingEquiv f hf hi)).trans a.symm
  refine ⟨e, ?_, fun x ↦ ?_⟩
  · exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L q).comp
      (UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion L q))
  · apply HeightOneSpectrum.adicCompletion.ext
    change UniformSpace.Completion.map f (↑(WithVal.toVal v x)) =
      (↑(WithVal.toVal v (σ x)))
    exact UniformSpace.Completion.map_coe
      (uniformContinuous_addMonoidHom_of_continuous hf) _

/-- A global automorphism preserving the chosen prime extends to an automorphism over the base
completion. Agreement on the dense base field ensures that the extension fixes its completion. -/
theorem lift_aut_preserving_adic_valuation {R S K L : Type*}
    [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    [Algebra K L] (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    (σ : Gal(L/K)) (hv : ∀ x, q.valuation L (σ x) = q.valuation L x) :
    ∃ e : Gal(q.adicCompletion L / p.adicCompletion K), Continuous e ∧
      ∀ x : L, e (algebraMap L _ x) = algebraMap L _ (σ x) := by
  obtain ⟨g, hg, hx⟩ := exists_adicCompletion_ringEquiv q σ.toRingEquiv hv
  let ι := algebraMap (p.adicCompletion K) (q.adicCompletion L)
  have hi : Continuous ι := continuous_algebraMap _ _
  have hfix : g ∘ ι = ι := by
    apply (p.denseRange_algebraMap K).equalizer (hg.comp hi) hi
    funext x
    change g (ι (algebraMap K _ x)) = ι (algebraMap K _ x)
    rw [show ι (algebraMap K _ x) = algebraMap L _ (algebraMap K L x) by
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]]
    simpa only [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] using
      hx (algebraMap K L x)
  exact ⟨{ g with commutes' := congrFun hfix }, hg, hx⟩

/-- A global automorphism stabilizing the chosen prime extends to the completed fields. -/
theorem lift_decomposition_aut {R S K L : Type*}
    [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    [IsIntegralClosure S R L] (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] (g : Gal(L/K))
    (hg : g ∈ MulAction.stabilizer Gal(L/K) (algebraMap S L '' (q.asIdeal : Set S))) :
    ∃ e : Gal(q.adicCompletion L / p.adicCompletion K), ∀ x : L,
      algebraMap L _ (g x) = e (algebraMap L _ x) := by
  let τ := galRestrict R K L S g
  have hc (x : S) : algebraMap S L (τ x) = g (algebraMap S L x) :=
    algebraMap_galRestrict_apply R g x
  have hset : Set.image (fun x : L ↦ g x) (algebraMap S L '' (q.asIdeal : Set S)) =
      algebraMap S L '' (q.asIdeal : Set S) := hg
  have hmap : q.asIdeal.map τ.toRingEquiv.toRingHom = q.asIdeal := by
    apply SetLike.coe_injective
    apply Set.image_injective.mpr (IsFractionRing.injective S L)
    have him : ((q.asIdeal.map τ.toRingEquiv.toRingHom : Ideal S) : Set S) = τ '' (q.asIdeal : Set S) :=
      Set.ext fun _ ↦ Ideal.mem_map_iff_of_surjective _ τ.surjective
    rw [him, Set.image_image]
    simpa only [Set.image_image, Function.comp_def, hc] using hset
  obtain ⟨e, _, he⟩ := lift_aut_preserving_adic_valuation p q g
    (valuation_congr_fraction_aut q g.toRingEquiv τ.toRingEquiv hmap (fun x ↦ (hc x).symm))
  exact ⟨e, fun x ↦ (he x).symm⟩

/-- Restriction is the decomposition-group isomorphism for the fraction fields
of a Dedekind domain and its integral closure. The subgroup fixes the image of q
as a subset of L. -/
theorem isGalois_adicCompletion_and_decompositionGroup_dedekind
    {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    [IsGalois K L] [IsIntegralClosure S R L]
    (p : IsDedekindDomain.HeightOneSpectrum R) (q : IsDedekindDomain.HeightOneSpectrum S)
    [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] :
    IsGalois (p.adicCompletion K) (q.adicCompletion L) ∧
      ∃ Φ : Gal(q.adicCompletion L / p.adicCompletion K) ≃*
          MulAction.stabilizer Gal(L/K) (algebraMap S L '' (q.asIdeal : Set S)),
        ∀ (σ : Gal(q.adicCompletion L / p.adicCompletion K)) (x : L),
          algebraMap L (q.adicCompletion L) ((Φ σ : Gal(L/K)) x) =
            σ (algebraMap L (q.adicCompletion L) x) := by
  exact ⟨isGalois_adicCompletion_of_dense p q, decompositionGroupEquiv_of_extension p q (lift_decomposition_aut p q)⟩

instance instIsGaloisAdicCompletion {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (𝔮 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)] :
    IsGalois (𝔭.adicCompletion K) (𝔮.adicCompletion L) :=
  isGalois_adicCompletion_of_dense 𝔭 𝔮

theorem exists_galoisEquiv_decompositionGroup {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (𝔮 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)] :
    ∃ Φ : Gal(𝔮.adicCompletion L / 𝔭.adicCompletion K) ≃*
        MulAction.stabilizer Gal(L/K) 𝔮.asIdeal,
      ∀ (σ : Gal(𝔮.adicCompletion L / 𝔭.adicCompletion K)) (x : L),
        algebraMap L (𝔮.adicCompletion L) ((Φ σ : Gal(L/K)) x) =
          σ (algebraMap L (𝔮.adicCompletion L) x) :=
  by
    obtain ⟨_, Φ, hΦ⟩ := isGalois_adicCompletion_and_decompositionGroup_dedekind
      (K := K) (L := L) 𝔭 𝔮
    exact ⟨Φ.trans (MulEquiv.subgroupCongr (stabilizer_primeImage_eq 𝔮)), hΦ⟩

end NumberField.HeightOneSpectrum
