/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import NumberFields_Keune_2023.Ch10.Theorem_10_101

/-! # Proposition 10.44 · Keune, *Number Fields* -/

@[expose] public section

open NumberField IsDedekindDomain

namespace NumberField.HeightOneSpectrum

open scoped WithZero Valued Topology NumberField
open IsLocalRing Filter

private theorem completion_residue_surjective {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : HeightOneSpectrum R) : Function.Surjective
      ((IsLocalRing.residue (p.adicCompletionIntegers K)).comp (algebraMap R (p.adicCompletionIntegers K))) := by
  let E := p.adicCompletion K
  let O := p.adicCompletionIntegers K
  let v : Valuation E ℤᵐ⁰ := Valued.v
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  let B : Set E := {x | v (x - (y : E)) < 1}
  have hB : B ∈ 𝓝 (y : E) := by
    apply Valued.mem_nhds.mpr
    refine ⟨1,?_⟩
    intro x hx
    change v (x - (y : E)) < 1
    simpa [v, Valuation.restrict_lt_iff_lt_embedding] using hx
  have hO : IsOpen (O : Set E) := Valued.isOpen_valuationSubring E
  obtain ⟨a,ha,haO⟩ := (p.denseRange_algebraMap K).mem_nhds (inter_mem hB (hO.mem_nhds y.property))
  have haO' : p.valuation K a ≤ 1 := by
    change v (algebraMap K E a) ≤ 1 at haO
    have h : v (algebraMap K E a) = p.valuation K a := p.valuedAdicCompletion_eq_valuation' a
    rwa [h] at haO
  obtain ⟨r,hr⟩ := p.exists_valuation_sub_lt_of_integer haO' 1
  have hr' : v (algebraMap R E r - algebraMap K E a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K E,← map_sub]
    have h : v (algebraMap K E (algebraMap R K r - a)) = p.valuation K (algebraMap R K r - a) :=
      p.valuedAdicCompletion_eq_valuation' _
    rw [h]
    simpa using hr
  have hnear : v (algebraMap R E r - y) < 1 := by
    rw [← sub_add_sub_cancel (algebraMap R E r) (algebraMap K E a) (y : E)]
    exact (v.map_add _ _).trans_lt (max_lt hr' ha)
  refine ⟨r,?_⟩
  apply Ideal.Quotient.eq.mpr
  rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact hnear.ne

private theorem completion_residue_ker {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : HeightOneSpectrum R) : RingHom.ker
      ((IsLocalRing.residue (p.adicCompletionIntegers K)).comp (algebraMap R (p.adicCompletionIntegers K)))
        = p.asIdeal := by
  let O := p.adicCompletionIntegers K
  ext r
  change Ideal.Quotient.mk (maximalIdeal O) (algebraMap R O r) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v (algebraMap R (p.adicCompletion K) r) ≠ 1 ↔ _
  rw [IsScalarTower.algebraMap_apply R K (p.adicCompletion K)]
  have h : (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰)
      (algebraMap K (p.adicCompletion K) (algebraMap R K r)) = p.valuation K (algebraMap R K r) :=
    p.valuedAdicCompletion_eq_valuation' _
  rw [h,p.valuation_of_algebraMap]
  simpa [Ideal.primeCompl] using not_congr (p.intValuation_eq_one_iff_mem_primeCompl r)

private noncomputable def completion_residue_equiv {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : HeightOneSpectrum R) : R ⧸ p.asIdeal ≃+* ResidueField (p.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (completion_residue_ker (K:=K) p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (completion_residue_surjective (K:=K) p))

private theorem completion_residue_equiv_mk {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : HeightOneSpectrum R) (x : R) :
    completion_residue_equiv (K:=K) p (Ideal.Quotient.mk p.asIdeal x) =
      IsLocalRing.residue _ (algebraMap R (p.adicCompletionIntegers K) x) := by
  simp [completion_residue_equiv,RingHom.quotientKerEquivOfSurjective_apply_mk]

section Comparison
variable {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [Module.IsTorsionFree R S]
    (𝔭 : HeightOneSpectrum R) (𝔮 : HeightOneSpectrum S)
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)]

/-- The normalized valuation on a completion restricts by the global ramification exponent. -/
theorem completion_valuation_pow (x : 𝔭.adicCompletion K) :
    Valued.v (algebraMap (𝔭.adicCompletion K) (𝔮.adicCompletion L) x) =
      (Valued.v x : ℤᵐ⁰)^𝔭.asIdeal.ramificationIdx' 𝔮.asIdeal := by
  let F := 𝔭.adicCompletion K
  let E := 𝔮.adicCompletion L
  let a := algebraMap F E
  let vF : Valuation F ℤᵐ⁰ := Valued.v
  let vE : Valuation E ℤᵐ⁰ := Valued.v
  let e := 𝔭.asIdeal.ramificationIdx' 𝔮.asIdeal
  have he : e ≠ 0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver 𝔮.asIdeal 𝔭.ne_bot
  by_cases hx : x = 0
  · simp [hx,he,e]
  have ha : a x ≠ 0 := (map_ne_zero a).mpr hx
  have hF : {y : F | vF y = vF x} ∈ 𝓝 x := Valued.locally_const ((map_ne_zero vF).mpr hx)
  have hE : {y : E | vE y = vE (a x)} ∈ 𝓝 (a x) := Valued.locally_const ((map_ne_zero vE).mpr ha)
  have ha_cont : Continuous a := continuous_algebraMap F E
  have hE' : a ⁻¹' {y : E | vE y = vE (a x)} ∈ 𝓝 x := ha_cont.continuousAt.preimage_mem_nhds hE
  obtain ⟨k,hkF,hkE⟩ := (𝔭.denseRange_algebraMap K).mem_nhds (inter_mem hF hE')
  change vF (algebraMap K F k) = vF x at hkF
  change vE (a (algebraMap K F k)) = vE (a x) at hkE
  change vE (a x) = vF x ^ e
  rw [← hkF,← hkE]
  have hfval : vF (algebraMap K F k) = 𝔭.valuation K k := 𝔭.valuedAdicCompletion_eq_valuation' k
  have heval : vE (a (algebraMap K F k)) = 𝔮.valuation L (algebraMap K L k) := by
    change vE (algebraMap F E (algebraMap K F k)) = _
    rw [← IsScalarTower.algebraMap_apply K F E, IsScalarTower.algebraMap_apply K L E]
    exact 𝔮.valuedAdicCompletion_eq_valuation' _
  rw [hfval,heval]
  exact (𝔭.valuation_liesOver L 𝔮 k).symm

/-- The local field valuation extends the valuation of the base completion. -/
theorem completionValuationExtension :
    (Valued.v : Valuation (𝔭.adicCompletion K) ℤᵐ⁰).HasExtension
      (Valued.v : Valuation (𝔮.adicCompletion L) ℤᵐ⁰) := by
  constructor
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  change (Valued.v x : ℤᵐ⁰) ≤ 1 ↔
    Valued.v (algebraMap (𝔭.adicCompletion K) (𝔮.adicCompletion L) x) ≤ 1
  rw [completion_valuation_pow 𝔭 𝔮]
  exact (pow_le_one_iff_of_nonneg zero_le (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver 𝔮.asIdeal 𝔭.ne_bot)).symm

private theorem completion_free_and_finrank_canonical [Module.Finite R S] :
    letI : (Valued.v : Valuation (𝔭.adicCompletion K) ℤᵐ⁰).HasExtension
      (Valued.v : Valuation (𝔮.adicCompletion L) ℤᵐ⁰) := completionValuationExtension 𝔭 𝔮
    let ef := 𝔭.asIdeal.ramificationIdx' 𝔮.asIdeal * 𝔭.asIdeal.inertiaDeg' 𝔮.asIdeal
    Module.Free 𝒪[𝔭.adicCompletion K] 𝒪[𝔮.adicCompletion L] ∧
      Module.finrank 𝒪[𝔭.adicCompletion K] 𝒪[𝔮.adicCompletion L] = ef ∧
      Module.finrank (𝔭.adicCompletion K) (𝔮.adicCompletion L) = ef := by
  let F := 𝔭.adicCompletion K
  let E := 𝔮.adicCompletion L
  letI : (Valued.v : Valuation F ℤᵐ⁰).HasExtension (Valued.v : Valuation E ℤᵐ⁰) :=
    completionValuationExtension 𝔭 𝔮
  let f := 𝔭.asIdeal.inertiaDeg' 𝔮.asIdeal
  let e := 𝔭.asIdeal.ramificationIdx' 𝔮.asIdeal
  let i : R ⧸ 𝔭.asIdeal ≃+* 𝓀[F] := completion_residue_equiv (K:=K) 𝔭
  let j : S ⧸ 𝔮.asIdeal ≃+* 𝓀[E] := completion_residue_equiv (K:=L) 𝔮
  have hc : (algebraMap 𝓀[F] 𝓀[E]).comp i.toRingHom =
      j.toRingHom.comp (algebraMap (R ⧸ 𝔭.asIdeal) (S ⧸ 𝔮.asIdeal)) := by
    apply RingHom.ext
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    change algebraMap 𝓀[F] 𝓀[E] (i (Ideal.Quotient.mk 𝔭.asIdeal r)) =
      j (Ideal.Quotient.mk 𝔮.asIdeal (algebraMap R S r))
    let rF : 𝒪[F] := algebraMap R (𝔭.adicCompletionIntegers K) r
    let rE : 𝒪[E] := algebraMap S (𝔮.adicCompletionIntegers L) (algebraMap R S r)
    have hi : i (Ideal.Quotient.mk 𝔭.asIdeal r) = IsLocalRing.residue 𝒪[F] rF :=
      completion_residue_equiv_mk 𝔭 r
    have hj : j (Ideal.Quotient.mk 𝔮.asIdeal (algebraMap R S r)) = IsLocalRing.residue 𝒪[E] rE :=
      completion_residue_equiv_mk 𝔮 (algebraMap R S r)
    rw [hi,hj]
    change IsLocalRing.residue 𝒪[E] (algebraMap 𝒪[F] 𝒪[E] rF) = IsLocalRing.residue 𝒪[E] rE
    apply congrArg (IsLocalRing.residue 𝒪[E])
    apply Subtype.ext
    change algebraMap F E (algebraMap R F r) = algebraMap S E (algebraMap R S r)
    rw [IsScalarTower.algebraMap_apply R K F,← IsScalarTower.algebraMap_apply K F E,
      IsScalarTower.algebraMap_apply K L E,← IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply S L E]
  have hf : Module.finrank 𝓀[F] 𝓀[E] = f :=
    (Algebra.finrank_eq_of_equiv_equiv i j hc).symm.trans (Ideal.inertiaDeg'_algebraMap _ _).symm
  have hfinite : Module.Finite 𝓀[F] 𝓀[E] := Module.finite_of_finrank_pos (by
    rw [hf]; exact Ideal.inertiaDeg'_pos 𝔭.asIdeal 𝔮.asIdeal)
  have hvF := 𝔭.valuedAdicCompletion_surjective K
  have hvE := 𝔮.valuedAdicCompletion_surjective L
  have he := completion_valuation_pow (K := K) (L := L) 𝔭 𝔮
  obtain ⟨hfree,hrank⟩ := Valuation.free_integer_of_isCompleteDiscrete hfinite hvF hvE e he
  have hdegree := Valuation.finrank_eq_mul_residueField_finrank hfinite hvF hvE e he
  exact ⟨hfree,hrank.trans (congrArg (e*·) hf),hdegree.trans (congrArg (e*·) hf)⟩

end Comparison

/-- The corresponding result over the fraction field of a general Dedekind domain. -/
theorem adicCompletion_free_and_finrank_dedekind
    {R S K L : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure S R L]
    (𝔭 : HeightOneSpectrum R) (𝔮 : HeightOneSpectrum S)
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [alg : Algebra (𝔭.adicCompletionIntegers K) (𝔮.adicCompletionIntegers L)]
    (hmap : ∀ x : 𝔭.adicCompletionIntegers K,
      ((algebraMap (𝔭.adicCompletionIntegers K) (𝔮.adicCompletionIntegers L) x :
          𝔮.adicCompletionIntegers L) : 𝔮.adicCompletion L) =
        algebraMap (𝔭.adicCompletion K) (𝔮.adicCompletion L) (x : 𝔭.adicCompletion K)) :
    let ef := 𝔭.asIdeal.ramificationIdx' 𝔮.asIdeal * 𝔭.asIdeal.inertiaDeg' 𝔮.asIdeal
    Module.Free (𝔭.adicCompletionIntegers K) (𝔮.adicCompletionIntegers L) ∧
      Module.finrank (𝔭.adicCompletionIntegers K) (𝔮.adicCompletionIntegers L) = ef ∧
      Module.finrank (𝔭.adicCompletion K) (𝔮.adicCompletion L) = ef := by
  let F := 𝔭.adicCompletion K
  let E := 𝔮.adicCompletion L
  let O := 𝔭.adicCompletionIntegers K
  let P := 𝔮.adicCompletionIntegers L
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K L
  letI : Module.IsTorsionFree R S := inferInstance
  letI : (Valued.v : Valuation F ℤᵐ⁰).HasExtension (Valued.v : Valuation E ℤᵐ⁰) :=
    completionValuationExtension 𝔭 𝔮
  let canonical : Algebra O P := Valuation.HasExtension.instAlgebra_valuationSubring
    (Valued.v : Valuation F ℤᵐ⁰) (Valued.v : Valuation E ℤᵐ⁰)
  have hA : alg = canonical := by
    apply Algebra.algebra_ext
    intro r
    apply Subtype.ext
    change _ = algebraMap F E (r : F)
    exact hmap r
  dsimp only
  rw [hA]
  exact completion_free_and_finrank_canonical 𝔭 𝔮

theorem adicCompletion_free_and_finrank_eq_ramification_mul_inertia
    (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (𝔮 : HeightOneSpectrum (𝓞 L))
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [alg : Algebra (𝔭.adicCompletionIntegers K) (𝔮.adicCompletionIntegers L)]
    (hmap : ∀ x : 𝔭.adicCompletionIntegers K,
      ((algebraMap (𝔭.adicCompletionIntegers K) (𝔮.adicCompletionIntegers L) x :
          𝔮.adicCompletionIntegers L) : 𝔮.adicCompletion L) =
        algebraMap (𝔭.adicCompletion K) (𝔮.adicCompletion L) (x : 𝔭.adicCompletion K)) :
    let ef := 𝔮.asIdeal.ramificationIdx (𝓞 K) * 𝔮.asIdeal.inertiaDeg (𝓞 K)
    Module.Free (𝔭.adicCompletionIntegers K) (𝔮.adicCompletionIntegers L) ∧
      Module.finrank (𝔭.adicCompletionIntegers K) (𝔮.adicCompletionIntegers L) = ef ∧
      Module.finrank (𝔭.adicCompletion K) (𝔮.adicCompletion L) = ef := by
  have h := adicCompletion_free_and_finrank_dedekind 𝔭 𝔮 hmap
  dsimp only at h
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ 𝔭.ne_bot,
    Ideal.inertiaDeg'_eq_inertiaDeg] at h
  exact h

end NumberField.HeightOneSpectrum
