/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Remark_10_115
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import NumberFields_Keune_2023.Ch10.Proposition_10_111
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Topology.Algebra.UniformRing

/-! # Proposition 10.46 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped TensorProduct Topology WithZero nonZeroDivisors NNReal
open IsDedekindDomain Filter Set MonoidWithZeroHom

universe u

open NumberField

namespace NumberField.HeightOneSpectrum

theorem denseRange_diagonal_adicCompletion
    {S L ι : Type*} [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    [Finite ι] (q : ι → HeightOneSpectrum S) (hq : Function.Injective q) :
    DenseRange (fun a : L => fun i : ι => algebraMap L ((q i).adicCompletion L) a) := by
  classical
  letI := Fintype.ofFinite ι
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨J, _, t, ht, hsub⟩ := hU
  have hpoint (i : ι) : ∃ a : L, t i ∈ 𝓝 (algebraMap L ((q i).adicCompletion L) a) := by
    have hd := (q i).denseRange_algebraMap L (x i)
    have hi : interior (t i) ∈ 𝓝 (x i) := interior_mem_nhds.mpr (ht i)
    obtain ⟨z, hz, ⟨a, rfl⟩⟩ := (mem_closure_iff_nhds.mp hd) _ hi
    exact ⟨a, mem_interior_iff_mem_nhds.mp hz⟩
  choose a ha using hpoint
  have hball (i : ι) : ∃ k : ℤ, ∀ z : (q i).adicCompletion L,
      Valued.v (z - algebraMap L ((q i).adicCompletion L) (a i)) < WithZero.exp k → z ∈ t i := by
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp (ha i)
    let c : ℤᵐ⁰ := ValueGroup₀.embedding γ.val
    have hc : c ≠ 0 := by
      intro h
      have he := ValueGroup₀.embedding_injective (h.trans (map_zero _).symm)
      exact Units.ne_zero γ he
    refine ⟨WithZero.log c, fun z hz => hγ ?_⟩
    rw [WithZero.exp_log hc] at hz
    exact (Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr hz
  choose k hk using hball
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite S⁰ a
  choose b hb using hd
  have hdne : (algebraMap S L (d : S)) ≠ 0 :=
    by simpa using (FaithfulSMul.algebraMap_injective S L).ne (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  let w (i : ι) : ℤᵐ⁰ := (q i).valuation L (algebraMap S L (d : S))
  have hw (i : ι) : w i ≠ 0 := by
    dsimp [w]
    exact ((q i).valuation L).ne_zero_iff.mpr hdne
  let n (i : ι) : ℕ := (k i + WithZero.log (w i)).natAbs + 1
  have hN (i : ι) : WithZero.exp (-(n i : ℤ)) < WithZero.exp (k i) * w i := by
    rw [← WithZero.exp_log (hw i), ← WithZero.exp_add, WithZero.exp_lt_exp]
    dsimp [n]
    omega
  obtain ⟨c, hc⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun i => (q i).asIdeal ^ n i)
    (fun i j hij => (q i).isCoprime_pow_of_ne (q j) (fun h => hij (hq h)) _ _) b
  let β : L := algebraMap S L c / algebraMap S L (d : S)
  refine ⟨(fun i => algebraMap L ((q i).adicCompletion L) β), hsub ?_, ⟨β, rfl⟩⟩
  intro i hi
  apply hk i
  rw [← map_sub]
  change Valued.v ((β - a i : L) : (q i).adicCompletion L) < WithZero.exp (k i)
  rw [(q i).valuedAdicCompletion_eq_valuation']
  have hβ : (β - a i) * algebraMap S L (d : S) = algebraMap S L (c - b i) := by
    dsimp [β]
    rw [sub_mul, div_mul_cancel₀ _ hdne, map_sub, hb i, Algebra.smul_def, mul_comm (a i)]
  have hbval : (q i).valuation L (algebraMap S L (c - b i)) ≤ WithZero.exp (-(n i : ℤ)) := by
    rw [(q i).valuation_of_algebraMap, (q i).intValuation_le_pow_iff_mem]
    exact hc i
  apply lt_of_mul_lt_mul_right ?_ (show 0 ≤ w i from bot_le)
  calc
    (q i).valuation L (β - a i) * w i = (q i).valuation L (algebraMap S L (c - b i)) := by
      change (q i).valuation L (β - a i) * (q i).valuation L (algebraMap S L (d : S)) = _
      rw [← map_mul, hβ]
    _ ≤ WithZero.exp (-(n i : ℤ)) := hbval
    _ < WithZero.exp (k i) * w i := hN i

/-- The continuous algebra on the completions extending the map of the global fields. -/
theorem exists_adicCompletion_algebra
    {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Module.IsTorsionFree R S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S) [q.asIdeal.LiesOver p.asIdeal] :
    ∃ a : Algebra (p.adicCompletion K) (q.adicCompletion L), letI := a
      ContinuousSMul (p.adicCompletion K) (q.adicCompletion L) ∧
      IsScalarTower K (p.adicCompletion K) (q.adicCompletion L) := by
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  let vF := p.valuation K
  let vE := q.valuation L
  let φ : WithVal vF →+* WithVal vE := WithVal.map vF vE (algebraMap K L)
  have hφ : Continuous φ := by
    apply continuous_of_tendsto_nhds_zero φ
    intro U hU
    change φ ⁻¹' U ∈ 𝓝 0
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
    let t : ℤᵐ⁰ := ValueGroup₀.embedding γ.val
    have ht : t ≠ 0 := fun h => Units.ne_zero γ (ValueGroup₀.embedding_injective (h.trans (map_zero _).symm))
    let ε : ℤᵐ⁰ := WithZero.exp (min (WithZero.log t - 1) 0)
    have hεlt : ε < t := by
      rw [← WithZero.exp_log ht]
      apply WithZero.exp_lt_exp.mpr
      exact (min_le_left _ _).trans_lt (by omega)
    have hεle : ε ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]
      exact min_le_right _ _
    have hεne : ε ≠ 0 := WithZero.exp_ne_zero
    obtain ⟨a, ha⟩ := p.valuation_surjective K ε
    let a' : WithVal vF := (WithVal.equiv vF).symm a
    have ha' : (Valued.v : Valuation (WithVal vF) ℤᵐ⁰) a' = ε := ha
    let δ := Units.mk0 ((Valued.v : Valuation (WithVal vF) ℤᵐ⁰).restrict a') (by
      intro h
      exact hεne (ha' ▸ ((Valuation.restrict_eq_zero_iff _).mp h)))
    refine Valued.mem_nhds_zero.mpr ⟨δ, ?_⟩
    intro z hz
    have hz' : (Valued.v : Valuation (WithVal vF) ℤᵐ⁰) z < ε := by
      simpa only [Set.mem_setOf_eq, δ, Units.val_mk0, Valuation.restrict_lt_iff_lt_embedding,
        Valuation.embedding_restrict, ha'] using hz
    apply hγ
    change (Valued.v : Valuation (WithVal vE) ℤᵐ⁰).restrict (φ z) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    change vE (algebraMap K L (WithVal.equiv vF z)) < t
    rw [← p.valuation_liesOver L q]
    let n := p.asIdeal.ramificationIdx' q.asIdeal
    have hn : n ≠ 0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver q.asIdeal p.ne_bot
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change (Valued.v : Valuation (WithVal vF) ℤᵐ⁰) z ^ n < t
    rw [hm, pow_succ]
    exact (mul_le_of_le_one_left' (pow_le_one₀ bot_le (hz'.le.trans hεle))).trans_lt (hz'.trans hεlt)
  let φc := UniformSpace.Completion.mapRingHom φ hφ
  let f : F →+* E := (HeightOneSpectrum.adicCompletion.equiv L q).symm.toRingHom.comp
    (φc.comp (HeightOneSpectrum.adicCompletion.equiv K p).toRingHom)
  let a : Algebra F E := f.toAlgebra
  letI := a
  have hcont : Continuous f :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L q).comp
      (UniformSpace.Completion.continuous_map.comp (HeightOneSpectrum.adicCompletion.continuous_toCompletion K p))
  refine ⟨a, ?_, ?_⟩
  · constructor
    change Continuous (fun x : F × E => f x.1 * x.2)
    exact (hcont.comp continuous_fst).mul continuous_snd
  · apply IsScalarTower.of_algebraMap_eq
    intro k
    apply HeightOneSpectrum.adicCompletion.ext
    change (algebraMap K L k : (q.valuation L).Completion) =
      φc ((WithVal.equiv vF).symm k : (p.valuation K).Completion)
    rw [UniformSpace.Completion.mapRingHom_coe]
    rfl

/-- An integral CRT approximation in finitely many distinct completions. -/
theorem approximate_completion_integers
    {S L ι : Type*} [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    [Finite ι] (q : ι → HeightOneSpectrum S) (hq : Function.Injective q)
    (b : ∀ i, (q i).adicCompletionIntegers L) (n : ι → ℕ) :
    ∃ s : S, ∀ i, Valued.v (algebraMap S ((q i).adicCompletion L) s - (b i : (q i).adicCompletion L)) ≤
      WithZero.exp (-(n i : ℤ)) := by
  classical
  letI := Fintype.ofFinite ι
  have hpoint (i : ι) : ∃ a : S,
      Valued.v (algebraMap S ((q i).adicCompletion L) a - (b i : (q i).adicCompletion L)) ≤
        WithZero.exp (-(n i : ℤ)) := by
    let E := (q i).adicCompletion L
    let v : Valuation E ℤᵐ⁰ := Valued.v
    let t := WithZero.exp (-(n i : ℤ))
    have ht : t ≠ 0 := WithZero.exp_ne_zero
    have ht1 : t ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]
      exact neg_nonpos.mpr (Int.natCast_nonneg _)
    obtain ⟨r, hr⟩ := (q i).valuedAdicCompletion_surjective L t
    let γ := Units.mk0 (v.restrict r) (by
      intro h
      exact ht (hr ▸ ((Valuation.restrict_eq_zero_iff _).mp h)))
    have hB : {z : E | v (z - (b i : E)) < t} ∈ 𝓝 (b i : E) := by
      apply Valued.mem_nhds.mpr
      refine ⟨γ,?_⟩
      intro z hz
      change v.restrict (z - (b i : E)) < v.restrict r at hz
      rw [Valuation.restrict_lt_iff_lt_embedding, Valuation.embedding_restrict, hr] at hz
      exact hz
    obtain ⟨a, ha⟩ := (q i).denseRange_algebraMap L |>.mem_nhds hB
    change v (algebraMap L E a - (b i : E)) < t at ha
    have hval : (q i).valuation L a ≤ 1 := by
      rw [← (q i).valuedAdicCompletion_eq_valuation' a]
      change v (algebraMap L E a) ≤ 1
      rw [← sub_add_cancel (algebraMap L E a) (b i : E)]
      exact (v.map_add _ _).trans (max_le (ha.le.trans ht1) (b i).property)
    obtain ⟨c, hc⟩ := (q i).exists_valuation_sub_lt_of_integer hval (Units.mk0 t ht)
    have hc' : v (algebraMap S E c - algebraMap L E a) < t := by
      rw [IsScalarTower.algebraMap_apply S L E, ← map_sub]
      have h : v (algebraMap L E (algebraMap S L c - a)) = (q i).valuation L (algebraMap S L c - a) := (q i).valuedAdicCompletion_eq_valuation' _
      rw [h]
      exact hc
    refine ⟨c, ?_⟩
    change v (algebraMap S E c - (b i : E)) ≤ t
    rw [← sub_add_sub_cancel (algebraMap S E c) (algebraMap L E a) (b i : E)]
    exact (v.map_add _ _).trans (max_le hc'.le ha.le)
  choose a ha using hpoint
  obtain ⟨s, hs⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun i => (q i).asIdeal ^ n i)
    (fun i j hij => (q i).isCoprime_pow_of_ne (q j) (fun h => hij (hq h)) _ _) a
  refine ⟨s, fun i => ?_⟩
  let E := (q i).adicCompletion L
  let v : Valuation E ℤᵐ⁰ := Valued.v
  have hv : v (algebraMap S E s - algebraMap S E (a i)) ≤ WithZero.exp (-(n i : ℤ)) := by
    rw [← map_sub]
    change Valued.v (algebraMap S E (s - a i)) ≤ _
    rw [IsScalarTower.algebraMap_apply S L E]
    have h : Valued.v (algebraMap L E (algebraMap S L (s - a i))) = (q i).valuation L (algebraMap S L (s - a i)) := (q i).valuedAdicCompletion_eq_valuation' _
    rw [h, (q i).valuation_of_algebraMap, (q i).intValuation_le_pow_iff_mem]
    exact hs i
  change v (algebraMap S E s - (b i : E)) ≤ _
  rw [← sub_add_sub_cancel (algebraMap S E s) (algebraMap S E (a i)) (b i : E)]
  exact (v.map_add _ _).trans (max_le hv (ha i))

private theorem completion_tensor_surjective
    {R S K L ι : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [FiniteDimensional K L]
    [Finite ι] (p : HeightOneSpectrum R) (q : ι → HeightOneSpectrum S)
    (hq : Function.Injective q)
    [∀ i, Algebra (p.adicCompletion K) ((q i).adicCompletion L)]
    [∀ i, ContinuousSMul (p.adicCompletion K) ((q i).adicCompletion L)]
    [∀ i, IsScalarTower K (p.adicCompletion K) ((q i).adicCompletion L)] :
    Function.Surjective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom (p.adicCompletion K) (p.adicCompletion K) ((q i).adicCompletion L))
        (IsScalarTower.toAlgHom K L ((q i).adicCompletion L)) (fun _ _ ↦ Commute.all _ _)) := by
  let F := p.adicCompletion K
  letI : Valuation.IsNontrivial (Valued.v : Valuation F ℤᵐ⁰) := by
    obtain ⟨x, hx⟩ := p.valuedAdicCompletion_surjective K (WithZero.exp (-1))
    exact ⟨x, by rw [hx]; simp, by rw [hx, ← WithZero.exp_zero]; norm_num⟩
  letI : Valuation.RankOne (Valued.v : Valuation F ℤᵐ⁰) :=
    Valuation.IsRankOneDiscrete.rankOne _ (by norm_num : (1 : ℝ≥0) < 2)
  letI : NontriviallyNormedField F := Valued.toNontriviallyNormedField F ℤᵐ⁰
  let Φ : F ⊗[K] L →ₗ[F] (∀ i, (q i).adicCompletion L) :=
    (AlgHom.pi fun i ↦
      Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom F F ((q i).adicCompletion L))
        (IsScalarTower.toAlgHom K L ((q i).adicCompletion L)) (fun _ _ ↦ Commute.all _ _)).toLinearMap
  have hd : DenseRange Φ := by
    apply (denseRange_diagonal_adicCompletion q hq).mono
    rintro _ ⟨a, rfl⟩
    refine ⟨1 ⊗ₜ a, ?_⟩
    funext i
    change algebraMap F ((q i).adicCompletion L) 1 * algebraMap L ((q i).adicCompletion L) a = _
    rw [map_one, one_mul]
  change Function.Surjective Φ
  rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
  exact hd.closure_range

private theorem completion_tensor_bijective_of_sum
    {R S K L ι : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [FiniteDimensional K L]
    [Fintype ι] (p : HeightOneSpectrum R) (q : ι → HeightOneSpectrum S)
    (hq : Function.Injective q)
    [∀ i, Algebra (p.adicCompletion K) ((q i).adicCompletion L)]
    [∀ i, ContinuousSMul (p.adicCompletion K) ((q i).adicCompletion L)]
    [∀ i, IsScalarTower K (p.adicCompletion K) ((q i).adicCompletion L)]
    (hdegree : ∑ i, Module.finrank (p.adicCompletion K) ((q i).adicCompletion L) =
      Module.finrank K L) :
    Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom (p.adicCompletion K) (p.adicCompletion K) ((q i).adicCompletion L))
        (IsScalarTower.toAlgHom K L ((q i).adicCompletion L)) (fun _ _ ↦ Commute.all _ _)) := by
  let F := p.adicCompletion K
  let Φ : F ⊗[K] L →ₗ[F] (∀ i, (q i).adicCompletion L) :=
    (AlgHom.pi fun i ↦
      Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom F F ((q i).adicCompletion L))
        (IsScalarTower.toAlgHom K L ((q i).adicCompletion L)) (fun _ _ ↦ Commute.all _ _)).toLinearMap
  have hs : Function.Surjective Φ := completion_tensor_surjective p q hq
  letI : Module.Finite F (∀ i, (q i).adicCompletion L) := Module.Finite.of_surjective Φ hs
  letI (i : ι) : Module.Finite F ((q i).adicCompletion L) :=
    Module.Finite.of_surjective
      (LinearMap.proj i : (∀ j, (q j).adicCompletion L) →ₗ[F] (q i).adicCompletion L)
      (LinearMap.proj_surjective i)
  have heq : Module.finrank F (F ⊗[K] L) = Module.finrank F (∀ i, (q i).adicCompletion L) := by
    rw [Module.finrank_baseChange, Module.finrank_pi_fintype, hdegree]
  change Function.Bijective Φ
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hs, hs⟩

private theorem completion_finrank_sum
    {R S K L ι : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure S R L]
    [Fintype ι] (p : HeightOneSpectrum R) (q : ι → HeightOneSpectrum S)
    (e : ι ≃ p.asIdeal.primesOver S) (he : ∀ i, (e i).val = (q i).asIdeal)
    [∀ i : ι, Algebra (p.adicCompletion K) ((q i).adicCompletion L)]
    [∀ i : ι, ContinuousSMul (p.adicCompletion K) ((q i).adicCompletion L)]
    [∀ i : ι, IsScalarTower K (p.adicCompletion K) ((q i).adicCompletion L)] :
    ∑ i, Module.finrank (p.adicCompletion K) ((q i).adicCompletion L) = Module.finrank K L := by
  classical
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  letI : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  letI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree R L
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K L
  letI : Module.Flat R S := inferInstance
  letI : p.asIdeal.IsMaximal := p.isMaximal
  letI : Fintype (p.asIdeal.primesOver S) := Fintype.ofEquiv ι e
  have hdeg (i : ι) : Module.finrank (p.adicCompletion K) ((q i).adicCompletion L) =
      (q i).asIdeal.ramificationIdx R * (q i).asIdeal.inertiaDeg R := by
    letI : (q i).asIdeal.LiesOver p.asIdeal := he i ▸ (e i).property.2
    letI : (q i).asIdeal.IsMaximal := (q i).isMaximal
    letI : (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰).HasExtension
        (Valued.v : Valuation ((q i).adicCompletion L) ℤᵐ⁰) :=
      completionValuationExtension (K := K) (L := L) p (q i)
    letI : Algebra (p.adicCompletionIntegers K) ((q i).adicCompletionIntegers L) :=
      inferInstanceAs (Algebra (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰).valuationSubring
        (Valued.v : Valuation ((q i).adicCompletion L) ℤᵐ⁰).valuationSubring)
    have h := (adicCompletion_free_and_finrank_dedekind (K := K) (L := L) p (q i) (fun x => rfl)).2.2
    rw [Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal (q i).asIdeal p.ne_bot,
      Ideal.inertiaDeg'_eq_inertiaDeg p.asIdeal (q i).asIdeal] at h
    exact h
  calc
    ∑ i, Module.finrank (p.adicCompletion K) ((q i).adicCompletion L) =
      ∑ i, (q i).asIdeal.ramificationIdx R * (q i).asIdeal.inertiaDeg R :=
        Finset.sum_congr rfl fun i _ => hdeg i
    _ = ∑ r : p.asIdeal.primesOver S, r.val.ramificationIdx R * r.val.inertiaDeg R :=
        Fintype.sum_equiv e _ _ (fun i => by rw [he i])
    _ = Module.finrank R S := Ideal.sum_ramification_inertia_eq_finrank p.asIdeal S
    _ = Module.finrank K L := (Algebra.IsAlgebraic.finrank_of_isFractionRing R K S L).symm

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsFractionRing (𝓞 L) L]

theorem finrank_tensorProduct_eq (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Module.finrank (𝔭.adicCompletion K) (𝔭.adicCompletion K ⊗[K] L) = Module.finrank K L :=
  Module.finrank_baseChange

theorem adicCompletionCompletionMap_bijective (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)] :
    Function.Bijective (adicCompletionCompletionMap K L 𝔭) := by
  classical
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra (𝓞 K) L
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let e : completionPrimesAbove K L 𝔭 ≃ 𝔭.asIdeal.primesOver (𝓞 L) :=
    { toFun := fun q => ⟨q.val.asIdeal, q.property⟩
      invFun := fun Q => ⟨⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot Q.property⟩, Q.property⟩
      left_inv := fun q => by cases q; rfl
      right_inv := fun Q => rfl }
  letI : Fintype (completionPrimesAbove K L 𝔭) := Fintype.ofEquiv _ e.symm
  exact completion_tensor_bijective_of_sum 𝔭 (fun q : completionPrimesAbove K L 𝔭 => q.val)
    Subtype.val_injective (completion_finrank_sum 𝔭 (fun q : completionPrimesAbove K L 𝔭 => q.val) e (fun _ => rfl))

/-- The bundled `K_𝔭`-algebra isomorphism
`K_𝔭 ⊗_K L ≃ₐ[K_𝔭] ∏_{𝔮 | 𝔭S} L_𝔮` obtained from the bijective map `ψ_𝔭`. -/
noncomputable def adicCompletionCompletionEquiv (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)] :
    (𝔭.adicCompletion K ⊗[K] L) ≃ₐ[𝔭.adicCompletion K]
      (∀ 𝔮 : completionPrimesAbove K L 𝔭, 𝔮.1.adicCompletion L) :=
  AlgEquiv.ofBijective (adicCompletionCompletionMap K L 𝔭)
    (adicCompletionCompletionMap_bijective K L 𝔭)

/-- The bundled isomorphism `adicCompletionCompletionEquiv` agrees with `ψ_𝔭` on pure tensors. -/
theorem adicCompletionCompletionEquiv_tmul (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : completionPrimesAbove K L 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    (α : 𝔭.adicCompletion K) (β : L) (𝔮 : completionPrimesAbove K L 𝔭) :
    adicCompletionCompletionEquiv K L 𝔭 (α ⊗ₜ[K] β) 𝔮 =
      algebraMap (𝔭.adicCompletion K) (𝔮.1.adicCompletion L) α *
        algebraMap L (𝔮.1.adicCompletion L) β :=
  rfl

open IsDedekindDomain in

theorem adicCompletionMapDedekind_bijective
    {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure S R L]
    (𝔭 : HeightOneSpectrum R)
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      Algebra (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      ContinuousSMul (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)]
    [∀ 𝔮 : primesAboveDedekind S 𝔭,
      IsScalarTower K (𝔭.adicCompletion K) (𝔮.1.adicCompletion L)] :
    Function.Bijective (adicCompletionMapDedekind (S := S) (K := K) (L := L) 𝔭) := by
  classical
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  letI : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  letI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree R L
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K L
  letI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let e : primesAboveDedekind S 𝔭 ≃ 𝔭.asIdeal.primesOver S :=
    { toFun := fun q => ⟨q.val.asIdeal, q.val.isPrime, q.property⟩
      invFun := fun Q => ⟨⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot Q.property⟩, Q.property.2⟩
      left_inv := fun q => by cases q; rfl
      right_inv := fun Q => rfl }
  letI : Fintype (primesAboveDedekind S 𝔭) := Fintype.ofEquiv _ e.symm
  exact completion_tensor_bijective_of_sum 𝔭 (fun q : primesAboveDedekind S 𝔭 => q.val)
    Subtype.val_injective (completion_finrank_sum 𝔭 (fun q : primesAboveDedekind S 𝔭 => q.val) e (fun _ => rfl))

end NumberField.HeightOneSpectrum
