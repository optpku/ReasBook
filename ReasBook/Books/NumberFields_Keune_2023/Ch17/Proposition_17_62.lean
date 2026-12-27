/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Over
public import NumberFields_Keune_2023.Ch17.Proposition_17_75
public import NumberFields_Keune_2023.Ch10.Proposition_10_110
public import NumberFields_Keune_2023.Ch10.Corollary_10_117
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.FieldTheory.SeparableClosure

/-! # Proposition 17.24 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch17
open IsDedekindDomain

open Polynomial Filter Set MonoidWithZeroHom NumberField.HeightOneSpectrum
open scoped WithZero Topology nonZeroDivisors BigOperators
noncomputable section

theorem differentIdeal_map_of_monogenic_factor
    {A B A' B' F E F' E' : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDedekindDomain B]
    [Field F] [Field E] [Algebra A F] [IsFractionRing A F] [Algebra B E]
    [Algebra A B] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [IsScalarTower A B E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [IsIntegralClosure B A E]
    [Module.IsTorsionFree A B]
    [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] [CommRing B'] [IsDedekindDomain B']
    [Field F'] [Field E'] [Algebra A' F'] [IsFractionRing A' F'] [Algebra B' E']
    [Algebra A' B'] [Algebra F' E'] [Algebra A' E'] [IsScalarTower A' F' E']
    [IsScalarTower A' B' E'] [FiniteDimensional F' E'] [Algebra.IsSeparable F' E']
    [IsIntegralClosure B' A' E'] [Module.IsTorsionFree A' B']
    (r : A →+* A') (s : B →+* B')
    (comm : (algebraMap A' B').comp r = s.comp (algebraMap A B))
    (x : B) (hx : Algebra.adjoin A {x} = ⊤)
    (hx' : Algebra.adjoin A' {s x} = ⊤)
    (g : A'[X]) (hg : (minpoly A x).map r = minpoly A' (s x) * g)
    (hu : IsUnit (aeval (s x) g)) :
    differentIdeal A' B' = (differentIdeal A B).map s := by
  rw [differentIdeal_eq_span_aeval_derivative_minpoly (F := F) (E := E) x hx,
    differentIdeal_eq_span_aeval_derivative_minpoly (F := F') (E := E') (s x) hx',
    Ideal.map_span, Set.image_singleton, map_aeval_eq_aeval_map comm, ← derivative_map, hg,
    derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact (Ideal.span_singleton_mul_right_unit hu _).symm

private theorem dual_one_mem_iff_forall_trace
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
    (x : L) : x ∈ FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L) ↔
      ∀ s : S, Algebra.trace K L (x * algebraMap S L s) ∈ (algebraMap R K).range := by
  rw [FractionalIdeal.mem_dual (show (1 : FractionalIdeal S⁰ L) ≠ 0 from one_ne_zero)]
  constructor
  · intro h s
    exact h _ ((FractionalIdeal.mem_one_iff S⁰).mpr ⟨s, rfl⟩)
  · intro h y hy
    obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff S⁰).mp hy
    exact h s

private theorem clear_trace_denominator_at_prime
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
    (p : HeightOneSpectrum R) (x : L)
    (hvals : ∀ s : S, p.valuation K (Algebra.trace K L (x * algebraMap S L s)) ≤ 1) :
    ∃ r : R, r ∉ p.asIdeal ∧ r • x ∈ FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L) := by
  classical
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  obtain ⟨t, ht⟩ := Module.finite_def.mp (inferInstance : Module.Finite R S)
  have hd (u : Finset S) : ∃ r : R, r ∉ p.asIdeal ∧ ∀ s ∈ u,
      algebraMap R K r * (Algebra.trace K L (x * algebraMap S L s)) ∈ (algebraMap R K).range := by
    induction u using Finset.induction_on with
    | empty => exact ⟨1, Ideal.IsPrime.one_notMem p.isPrime, by simp⟩
    | @insert s u hsu ih =>
      obtain ⟨r, hr, hr'⟩ := ih
      obtain ⟨z, d, hd⟩ := p.exists_primeCompl_mul_eq_of_integer _ (hvals s)
      refine ⟨r * d, fun h => (p.isPrime.mem_or_mem h).elim hr d.property, ?_⟩
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · refine ⟨r*z, ?_⟩
        rw [map_mul, map_mul, mul_assoc, mul_comm (algebraMap R K (d : R)), hd]
      · obtain ⟨z, hz⟩ := hr' w hw
        refine ⟨(d:R)*z, ?_⟩
        rw [mul_comm r, map_mul, map_mul, mul_assoc, ← hz]
  obtain ⟨r, hr, htr⟩ := hd t
  refine ⟨r, hr, (dual_one_mem_iff_forall_trace (r • x)).2 ?_⟩
  intro s
  let Q : Submodule R S :=
    ((1 : Submodule R K)).comap
      ((((Algebra.trace K L).comp (LinearMap.mulLeft K (r • x))).restrictScalars R).comp
        (IsScalarTower.toAlgHom R S L).toLinearMap)
  have hQ : Submodule.span R (t : Set S) ≤ Q := by
    apply Submodule.span_le.mpr
    intro z hz
    change Algebra.trace K L ((r • x) * algebraMap S L z) ∈ (1 : Submodule R K)
    rw [smul_mul_assoc, ← algebraMap_smul K r, map_smul, Submodule.mem_one]
    change algebraMap R K r * _ ∈ (algebraMap R K).range
    exact htr z hz
  exact (Submodule.mem_one.mp (hQ (show s ∈ Submodule.span R (t : Set S) by rw [ht]; trivial)))

private theorem completion_integer_ringhom_ext
    {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L]
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S) [q.asIdeal.LiesOver p.asIdeal]
    (f g : p.adicCompletionIntegers K →+* q.adicCompletionIntegers L)
    (hf : ∀ r : R, f (algebraMap R (p.adicCompletionIntegers K) r) =
      algebraMap S (q.adicCompletionIntegers L) (algebraMap R S r))
    (hg : ∀ r : R, g (algebraMap R (p.adicCompletionIntegers K) r) =
      algebraMap S (q.adicCompletionIntegers L) (algebraMap R S r)) : f = g := by
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  let A := p.adicCompletionIntegers K
  let B := q.adicCompletionIntegers L
  let v : Valuation F ℤᵐ⁰ := Valued.v
  let w : Valuation E ℤᵐ⁰ := Valued.v
  obtain ⟨π,hπ⟩ := p.intValuation_exists_uniformizer
  let a : A := algebraMap R A π
  let c : B := algebraMap S B (algebraMap R S π)
  have ha : v (a : F) = WithZero.exp (-1) := by
    calc
      v (a : F) = p.valuation K (algebraMap R K π) := p.valuedAdicCompletion_eq_valuation π
      _ = _ := (p.valuation_of_algebraMap _).trans hπ
  have hc_lt : w (c : E) < 1 := by
    change Valued.v (algebraMap S E (algebraMap R S π)) < 1
    have he : Valued.v (algebraMap S E (algebraMap R S π)) = q.intValuation (algebraMap R S π) :=
      (q.valuedAdicCompletion_eq_valuation (algebraMap R S π)).trans (q.valuation_of_algebraMap _)
    rw [he, q.intValuation_lt_one_iff_mem]
    have hpπ : π ∈ p.asIdeal := by
      rw [← p.intValuation_lt_one_iff_mem, hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      decide
    change π ∈ q.asIdeal.under R
    rwa [← (show q.asIdeal.LiesOver p.asIdeal from inferInstance).over]
  have ha0 : (a : F) ≠ 0 := by
    intro h
    rw [h,map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  apply RingHom.ext
  intro x
  by_contra hx
  have hz0 : w ((f x : E) - (g x : E)) ≠ 0 := by
    apply w.ne_zero_iff.mpr
    exact sub_ne_zero.mpr (fun h => hx (Subtype.ext h))
  obtain ⟨n,hn⟩ := exists_pow_lt₀ hc_lt (Units.mk0 _ hz0)
  let u : Unit → HeightOneSpectrum R := fun _ => p
  have hu : Function.Injective u := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨r,hr⟩ := approximate_completion_integers u hu (fun _ => x) (fun _ => n)
  let z : A := ⟨((x : F) - algebraMap R F r) / (a : F)^n, by
    change v (((x : F) - algebraMap R F r) / (a : F)^n) ≤ 1
    rw [map_div₀,map_pow,ha, ← WithZero.exp_nsmul]
    have ht : WithZero.exp (n • (-1 : ℤ)) ≠ 0 := WithZero.exp_ne_zero
    apply (div_le_one₀ (bot_lt_iff_ne_bot.mpr ht)).mpr
    have h' := Valuation.map_sub_swap v (x : F) (algebraMap R F r)
    rw [h']
    simpa [u, nsmul_eq_mul] using hr ()⟩
  have hz : x - algebraMap R A r = a^n * z := by
    apply Subtype.ext
    change (x : F) - algebraMap R F r = (a : F)^n * (((x : F) - algebraMap R F r) / (a : F)^n)
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ ha0)]
  have hdiff : f x - g x = c^n * (f z - g z) := by
    have h1 := congrArg f hz
    have h2 := congrArg g hz
    simp only [map_sub,map_mul,map_pow,a] at h1 h2
    rw [hf r,hf π] at h1
    rw [hg r,hg π] at h2
    -- both maps agree on the common scalar r and the uniformizer π
    dsimp [c]
    rw [mul_sub, ← h1, ← h2]
    ring
  have hlt : w ((f x : E) - (g x : E)) ≤ (w (c : E))^n := by
    have he := congrArg (fun t : B => w (t : E)) hdiff
    change w ((f x : E) - (g x : E)) = w ((c : E)^n * ((f z : E) - (g z : E))) at he
    rw [he,map_mul,map_pow]
    exact mul_le_of_le_one_right' (f z - g z).property
  exact (not_lt_of_ge hlt) hn

@[reducible] private def completionIntegersAlgebra
    {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    [q.asIdeal.LiesOver p.asIdeal] [Module.IsTorsionFree R S]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] :
    Algebra (p.adicCompletionIntegers K) (q.adicCompletionIntegers L) :=
  letI := completionValuationExtension (K := K) (L := L) p q
  Valuation.HasExtension.instAlgebra_valuationSubring
    (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰)
    (Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰)

private theorem completionIntegersTower
    {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    [q.asIdeal.LiesOver p.asIdeal] [Module.IsTorsionFree R S]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] :
    letI := completionIntegersAlgebra (K := K) (L := L) p q
    IsScalarTower (p.adicCompletionIntegers K) (q.adicCompletionIntegers L) (q.adicCompletion L) := by
  letI := completionValuationExtension (K := K) (L := L) p q
  exact Valuation.HasExtension.instIsScalarTower_valuationSubring'
    (Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰)
    (Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰)

private theorem completionIntegersTorsionFree
    {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R S] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S)
    [q.asIdeal.LiesOver p.asIdeal] [Module.IsTorsionFree R S]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] :
    letI := completionIntegersAlgebra (K := K) (L := L) p q
    Module.IsTorsionFree (p.adicCompletionIntegers K) (q.adicCompletionIntegers L) := by
  letI := completionValuationExtension (K := K) (L := L) p q
  exact Valuation.HasExtension.instIsTorsionFreeInteger

private theorem different_completion_canonical
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
    [Module.IsTorsionFree R S]
    (p : HeightOneSpectrum R) (i₀ : NumberField.HeightOneSpectrum.primesAboveDedekind S p)
    [Fintype (NumberField.HeightOneSpectrum.primesAboveDedekind S p)]
    [∀ i : NumberField.HeightOneSpectrum.primesAboveDedekind S p,
      Algebra (p.adicCompletion K) (i.1.adicCompletion L)]
    [∀ i : NumberField.HeightOneSpectrum.primesAboveDedekind S p,
      ContinuousSMul (p.adicCompletion K) (i.1.adicCompletion L)]
    [∀ i : NumberField.HeightOneSpectrum.primesAboveDedekind S p,
      IsScalarTower K (p.adicCompletion K) (i.1.adicCompletion L)] :
    letI : i₀.1.asIdeal.LiesOver p.asIdeal := i₀.property
    letI := completionIntegersAlgebra (K := K) (L := L) p i₀.1
    letI := completionIntegersTorsionFree (K := K) (L := L) p i₀.1
    differentIdeal (p.adicCompletionIntegers K) (i₀.1.adicCompletionIntegers L) =
      (differentIdeal R S).map (algebraMap S (i₀.1.adicCompletionIntegers L)) := by
  classical
  let Q := NumberField.HeightOneSpectrum.primesAboveDedekind S p
  let F := p.adicCompletion K
  let E (i : Q) := i.1.adicCompletion L
  let A := p.adicCompletionIntegers K
  let B (i : Q) := i.1.adicCompletionIntegers L
  letI (i : Q) : i.1.asIdeal.LiesOver p.asIdeal := i.property
  letI (i : Q) : (Valued.v : Valuation F ℤᵐ⁰).HasExtension (Valued.v : Valuation (E i) ℤᵐ⁰) :=
    NumberField.HeightOneSpectrum.completionValuationExtension (K := K) (L := L) p i.1
  letI : IsFractionRing A F := inferInstanceAs (IsFractionRing (Valued.v : Valuation F ℤᵐ⁰).integer F)
  letI (i : Q) : IsFractionRing (B i) (E i) := inferInstanceAs
    (IsFractionRing (Valued.v : Valuation (E i) ℤᵐ⁰).integer (E i))
  letI : IsDiscreteValuationRing A := Valuation.valuationSubring_isDiscreteValuationRing _
  letI (i : Q) : IsDiscreteValuationRing (B i) := Valuation.valuationSubring_isDiscreteValuationRing _
  letI (i : Q) : Algebra A (B i) := completionIntegersAlgebra (K := K) (L := L) p i.1
  letI (i : Q) : Module.IsTorsionFree A (B i) := completionIntegersTorsionFree (K := K) (L := L) p i.1
  letI (i : Q) : IsScalarTower A (B i) (E i) := completionIntegersTower (K := K) (L := L) p i.1
  letI (i : Q) : FiniteDimensional F (E i) := by
    letI := NumberField.HeightOneSpectrum.completionRankOne (K := K) p
    letI := Valued.toNontriviallyNormedField F ℤᵐ⁰
    exact NumberField.HeightOneSpectrum.finiteDimensional_of_dense_global_image (K := K) (E := F)
      (i.1.denseRange_algebraMap L)
  letI (i : Q) : Algebra.IsSeparable F (E i) := by
    rw [← IntermediateField.isSeparable_top, ← NumberField.HeightOneSpectrum.adicCompletion_adjoin_global_eq_top_dedekind p i.1]
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).mpr
    rintro _ ⟨z, rfl⟩
    exact IsSeparable.tower_top F ((Algebra.IsSeparable.isSeparable K z).map
      (IsScalarTower.toAlgHom K L (E i)) (algebraMap L (E i)).injective)
  letI (i : Q) : Module.Finite A (B i) := by
    have h := (NumberField.HeightOneSpectrum.adicCompletion_free_and_finrank_dedekind (K := K) (L := L) p i.1 (fun x => rfl))
    letI : Module.Free A (B i) := h.1
    exact Module.finite_of_finrank_pos (by rw [h.2.1, ← h.2.2]; exact Module.finrank_pos)
  letI (i : Q) : Algebra.IsIntegral A (B i) := Algebra.IsIntegral.of_finite A (B i)
  letI (i : Q) : IsIntegralClosure (B i) A (E i) := IsIntegralClosure.of_isIntegrallyClosedIn
  let C := FractionalIdeal.dual R K (1 : FractionalIdeal S⁰ L)
  let D : FractionalIdeal (B i₀)⁰ (E i₀) := FractionalIdeal.dual A F 1
  let M : FractionalIdeal (B i₀)⁰ (E i₀) := FractionalIdeal.extendedHom (E i₀) (B i₀) C
  have hC (x : L) := dual_one_mem_iff_forall_trace (R := R) (S := S) (K := K) (L := L) x
  have hD (x : E i₀) := dual_one_mem_iff_forall_trace (R := A) (S := B i₀) (K := F) (L := E i₀) x
  have hM : (M : Submodule (B i₀) (E i₀)) =
      Submodule.span (B i₀) (algebraMap L (E i₀) '' (C : Set L)) := by
    change ((FractionalIdeal.extendedHom (E i₀) (B i₀) C : FractionalIdeal (B i₀)⁰ (E i₀)) : Submodule (B i₀) (E i₀)) = _
    rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.coe_extended_eq_span]
    have hmap (h : S⁰ ≤ Submonoid.comap (algebraMap S (B i₀)) (B i₀)⁰) :
        IsLocalization.map (S := L) (E i₀) (algebraMap S (B i₀)) h = algebraMap L (E i₀) := by
      apply IsLocalization.ringHom_ext S⁰
      ext s
      simp only [RingHom.comp_apply, IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply]
    rw [hmap]
  have hMone : (1 : E i₀) ∈ M := by
    rw [← FractionalIdeal.mem_coe, hM]
    apply Submodule.subset_span
    refine ⟨1, ?_, map_one _⟩
    exact (FractionalIdeal.one_le_dual_one R K) (FractionalIdeal.one_mem_one S⁰)
  have hMwhole (x : E i₀) (hx : x ∈ B i₀) : x ∈ M := by
    have h := (M : Submodule (B i₀) (E i₀)).smul_mem (⟨x,hx⟩ : B i₀) hMone
    change x * 1 ∈ (M : Submodule (B i₀) (E i₀)) at h
    rw [← FractionalIdeal.mem_coe]
    simpa only [mul_one] using h
  have htrace (i : Q) (x : E i) (hx : x ∈ B i) : Algebra.trace F (E i) x ∈ A := by
    let z : B i := ⟨x,hx⟩
    have h := Algebra.isIntegral_trace (R := A) (L := F) (F := E i)
      ((IsIntegralClosure.isIntegral_iff (A := B i)).mpr ⟨z,rfl⟩)
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    exact ha ▸ a.property
  have htrace_sum (x : L) : algebraMap K F (Algebra.trace K L x) =
      ∑ i : Q, Algebra.trace F (E i) (algebraMap L (E i) x) :=
    (NumberField.HeightOneSpectrum.norm_trace_eq_adicCompletion_prod_sum_dedekind (S := S) p x).2
  have hImageC (x : L) (hx : x ∈ C) : algebraMap L (E i₀) x ∈ D := by
    apply (hD _).2
    intro β
    let b (i : Q) : B i := if h : i = i₀ then h.symm ▸ β else 0
    let n (i : Q) := (WithZero.log (Valued.v (algebraMap L (E i) x) : ℤᵐ⁰)).natAbs
    have hbound (i : Q) : Valued.v (algebraMap L (E i) x) * WithZero.exp (-(n i : ℤ)) ≤ 1 := by
      by_cases hz : (Valued.v : Valuation (E i) ℤᵐ⁰) (algebraMap L (E i) x) = 0
      · rw [hz,zero_mul]; exact bot_le
      · rw [← WithZero.exp_log hz, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        dsimp [n]
        omega
    obtain ⟨s, hs⟩ := approximate_completion_integers (fun i : Q => i.val) Subtype.val_injective b n
    have hnear (i : Q) : algebraMap L (E i) x * ((b i : E i) - algebraMap S (E i) s) ∈ B i := by
      change Valued.v (algebraMap L (E i) x * ((b i : E i) - algebraMap S (E i) s)) ≤ 1
      rw [map_mul, Valuation.map_sub_swap]
      exact (mul_le_mul_right (hs i) _).trans (hbound i)
    let f (i : Q) := Algebra.trace F (E i) (algebraMap L (E i) (x * algebraMap S L s))
    have hsum : ∑ i, f i ∈ A := by
      rw [← htrace_sum]
      obtain ⟨r,hr⟩ := (hC x).1 hx s
      rw [← hr, ← IsScalarTower.algebraMap_apply R K F]
      exact (algebraMap R A r).property
    have hother (i : Q) (hi : i ∈ Finset.univ.erase i₀) : f i ∈ A := by
      apply htrace i
      have hi' : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hb : (b i : E i) = 0 := by simp [b,hi']
      have hn' := hnear i
      rw [hb,zero_sub,mul_neg,neg_mem_iff] at hn'
      simpa [map_mul, ← IsScalarTower.algebraMap_apply S L (E i)] using hn'
    have hsum' : ∑ i ∈ Finset.univ.erase i₀, f i ∈ A := A.toSubring.sum_mem hother
    have hf₀ : f i₀ ∈ A := by
      have h := A.toSubring.sub_mem hsum hsum'
      rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i₀), add_sub_cancel_left] at h
      exact h
    have hδ := htrace i₀ _ (hnear i₀)
    have hb₀ : (b i₀ : E i₀) = β := by simp [b]
    rw [hb₀, mul_sub, map_sub] at hδ
    have hf0' : Algebra.trace F (E i₀) (algebraMap L (E i₀) x * algebraMap S (E i₀) s) ∈ A := by
      simpa [f,map_mul, ← IsScalarTower.algebraMap_apply S L (E i₀)] using hf₀
    have h := A.toSubring.add_mem hδ hf0'
    rw [sub_add_cancel] at h
    exact ⟨⟨_,h⟩,rfl⟩
  have hsub : M ≤ D := by
    rw [← FractionalIdeal.coe_le_coe, hM]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hImageC x hx
  have hsup : D ≤ M := by
    intro x hx
    let y (i : Q) : E i := if h : i = i₀ then h.symm ▸ x else 0
    let U := Set.pi Set.univ (fun i : Q => {z : E i | Valued.v (z - y i) < (1 : ℤᵐ⁰)})
    have hU : U ∈ 𝓝 y := by
      rw [nhds_pi]
      apply Filter.pi_mem_pi Set.finite_univ
      intro i hi
      apply Valued.mem_nhds.mpr
      refine ⟨1,?_⟩
      intro z hz
      simpa only [Units.val_one, Valuation.restrict_lt_one_iff, Set.mem_setOf_eq] using hz
    obtain ⟨z, hz⟩ := (NumberField.HeightOneSpectrum.denseRange_diagonal_adicCompletion
      (fun i : Q => i.val) Subtype.val_injective).mem_nhds hU
    have hz' (i : Q) : Valued.v (algebraMap L (E i) z - y i) ≤ (1 : ℤᵐ⁰) :=
      (hz i (Set.mem_univ i)).le
    have hvals (s : S) : p.valuation K (Algebra.trace K L (z * algebraMap S L s)) ≤ 1 := by
      rw [← p.valuedAdicCompletion_eq_valuation']
      change algebraMap K F (Algebra.trace K L (z * algebraMap S L s)) ∈ A
      rw [htrace_sum]
      apply A.toSubring.sum_mem
      intro i hi
      rw [map_mul, ← IsScalarTower.algebraMap_apply S L (E i)]
      have hs : algebraMap S (E i) s ∈ B i := (algebraMap S (B i) s).property
      by_cases h : i = i₀
      · subst i
        have hy : y i₀ = x := by simp [y]
        have hdiff : algebraMap L (E i₀) z - x ∈ B i₀ := by
          change Valued.v (algebraMap L (E i₀) z - x) ≤ (1 : ℤᵐ⁰)
          simpa only [hy] using hz' i₀
        have h1 := htrace i₀ _ ((B i₀).toSubring.mul_mem hdiff hs)
        have h2 : Algebra.trace F (E i₀) (x * algebraMap S (E i₀) s) ∈ A := by
          obtain ⟨t,ht⟩ := (hD x).1 hx (algebraMap S (B i₀) s)
          exact ht ▸ t.property
        rw [sub_mul,map_sub] at h1
        have h3 := A.toSubring.add_mem h1 h2
        rwa [sub_add_cancel] at h3
      · apply htrace i
        apply (B i).toSubring.mul_mem _ hs
        change Valued.v (algebraMap L (E i) z) ≤ (1 : ℤᵐ⁰)
        simpa [y,h] using hz' i
    obtain ⟨r,hr,hrz⟩ := clear_trace_denominator_at_prime p z hvals
    have hmz : algebraMap L (E i₀) (r • z) ∈ M := by
      rw [← FractionalIdeal.mem_coe, hM]
      exact Submodule.subset_span ⟨r • z, hrz, rfl⟩
    have hru : IsUnit (algebraMap S (B i₀) (algebraMap R S r)) := by
      apply (Valuation.integer.integers (Valued.v : Valuation (E i₀) ℤᵐ⁰)).isUnit_iff_valuation_eq_one.mpr
      change Valued.v (algebraMap S (E i₀) (algebraMap R S r)) = 1
      rw [IsScalarTower.algebraMap_apply S L (E i₀)]
      have he : Valued.v (algebraMap L (E i₀) (algebraMap S L (algebraMap R S r))) =
          i₀.1.valuation L (algebraMap S L (algebraMap R S r)) := i₀.1.valuedAdicCompletion_eq_valuation' _
      rw [he, i₀.1.valuation_of_algebraMap, i₀.1.intValuation_eq_one_iff_mem_primeCompl]
      intro h
      apply hr
      rw [i₀.property.over]
      exact h
    obtain ⟨u,hu⟩ := hru
    have hzm := (M : Submodule (B i₀) (E i₀)).smul_mem (↑u⁻¹ : B i₀) hmz
    have hzM : algebraMap L (E i₀) z ∈ M := by
      have he : algebraMap L (E i₀) (r • z) =
          algebraMap (B i₀) (E i₀) (u : B i₀) * algebraMap L (E i₀) z := by
        rw [Algebra.smul_def, map_mul]
        congr 1
        rw [hu, IsScalarTower.algebraMap_apply R S L,
          ← IsScalarTower.algebraMap_apply S (B i₀) (E i₀),
          IsScalarTower.algebraMap_apply S L (E i₀)]
      rw [he, Algebra.smul_def, ← mul_assoc, ← map_mul] at hzm
      simpa using hzm
    have hdif : x - algebraMap L (E i₀) z ∈ B i₀ := by
      change Valued.v (x - algebraMap L (E i₀) z) ≤ (1 : ℤᵐ⁰)
      rw [Valuation.map_sub_swap]
      simpa [y] using hz' i₀
    exact (sub_add_cancel x (algebraMap L (E i₀) z)) ▸ (M : Submodule (B i₀) (E i₀)).add_mem (hMwhole _ hdif) hzM
  have hdual : M = D := le_antisymm hsub hsup
  apply (FractionalIdeal.coeIdeal_inj (K := E i₀)).mp
  rw [← FractionalIdeal.extendedHom_coeIdeal_eq_map (K := L),
    coeIdeal_differentIdeal A F (E i₀) (B i₀), coeIdeal_differentIdeal R K L S]
  change D⁻¹ = FractionalIdeal.extendedHom (E i₀) (B i₀) C⁻¹
  rw [map_inv₀]
  change D⁻¹ = M⁻¹
  rw [hdual]

theorem different_completion_eq_extension
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
    [Module.IsTorsionFree R S]

    (p : HeightOneSpectrum R) (q : HeightOneSpectrum S) [q.asIdeal.LiesOver p.asIdeal]
    [IsIntegrallyClosed (p.adicCompletionIntegers K)]
    [IsDedekindDomain (q.adicCompletionIntegers L)]
    [aOrig : Algebra (p.adicCompletionIntegers K) (q.adicCompletionIntegers L)]
    [Module.IsTorsionFree (p.adicCompletionIntegers K) (q.adicCompletionIntegers L)]
    [Algebra R (q.adicCompletionIntegers L)]
    [IsScalarTower R (p.adicCompletionIntegers K) (q.adicCompletionIntegers L)]
    [IsScalarTower R S (q.adicCompletionIntegers L)] :
    differentIdeal (p.adicCompletionIntegers K) (q.adicCompletionIntegers L) =
      (differentIdeal R S).map (algebraMap S (q.adicCompletionIntegers L)) := by
  classical
  let A := p.adicCompletionIntegers K
  let B := q.adicCompletionIntegers L
  let Q := NumberField.HeightOneSpectrum.primesAboveDedekind S p
  let F := p.adicCompletion K
  let E (i : Q) := i.1.adicCompletion L
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K L
  letI : p.asIdeal.IsMaximal := p.isMaximal
  let e : Q ≃ p.asIdeal.primesOver S :=
    { toFun := fun t => ⟨t.val.asIdeal, t.val.isPrime, t.property⟩
      invFun := fun T => ⟨⟨T.val, T.property.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot T.property⟩, T.property.2⟩
      left_inv := fun t => by cases t; rfl
      right_inv := fun T => rfl }
  letI : Fintype Q := Fintype.ofEquiv _ e.symm
  let i₀ : Q := ⟨q, inferInstance⟩
  letI (i : Q) : i.1.asIdeal.LiesOver p.asIdeal := i.property
  letI (i : Q) : Algebra F (E i) := Classical.choose (exists_adicCompletion_algebra (K := K) (L := L) p i.val)
  letI (i : Q) : ContinuousSMul F (E i) := (Classical.choose_spec (exists_adicCompletion_algebra (K := K) (L := L) p i.val)).1
  letI (i : Q) : IsScalarTower K F (E i) := (Classical.choose_spec (exists_adicCompletion_algebra (K := K) (L := L) p i.val)).2
  let aCan : Algebra A B := completionIntegersAlgebra (K := K) (L := L) p i₀.1
  have heq : aOrig = aCan := by
    apply Algebra.algebra_ext
    intro x
    have h := completion_integer_ringhom_ext (K := K) (L := L) p q aOrig.algebraMap aCan.algebraMap
      (fun r => by
        letI := aOrig
        change algebraMap A B (algebraMap R A r) = algebraMap S B (algebraMap R S r)
        rw [← IsScalarTower.algebraMap_apply R A B, ← IsScalarTower.algebraMap_apply R S B])
      (fun r => by
        apply Subtype.ext
        change algebraMap F (E i₀) (algebraMap R F r) = algebraMap S (E i₀) (algebraMap R S r)
        rw [IsScalarTower.algebraMap_apply R K F, ← IsScalarTower.algebraMap_apply K F (E i₀),
          IsScalarTower.algebraMap_apply S L (E i₀), ← IsScalarTower.algebraMap_apply R S L,
          IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply K L (E i₀)])
    exact DFunLike.congr_fun h x
  -- The source hypothesis that the ring maps form a commuting square identifies its algebra
  -- structure with the unique extension of the map to completions.
  subst aOrig
  exact different_completion_canonical p i₀

end

end NumberFieldText.Ch17
