/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Topology.Algebra.Module.Compact
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

@[expose] public section

open scoped WithZero

namespace NumberField.LocalField

open IsLocalRing Polynomial

theorem exists_residue_eq_and_irreducible_aeval
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
    (p : A[X]) (α : B) (hroot : residue B (aeval α p) = 0)
    (hsimple : residue B (aeval α p.derivative) ≠ 0) :
    ∃ γ : B, residue B γ = residue B α ∧ Irreducible (aeval γ p) := by
  by_cases h : Irreducible (aeval α p)
  · exact ⟨α, rfl, h⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hm := IsDiscreteValuationRing.irreducible_iff_uniformizer π |>.mp hπ
  have hπ0 : residue B π = 0 := (residue_eq_zero_iff π).mpr
    (hm.symm ▸ Ideal.mem_span_singleton_self π)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hm ▸ (residue_eq_zero_iff _).mp hroot)
  have hb0 : residue B b = 0 := by
    by_contra hbu
    have hi := (irreducible_mul_isUnit ((residue_ne_zero_iff_isUnit b).mp hbu)).mpr hπ
    exact h (hb ▸ hi)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hm ▸ (residue_eq_zero_iff _).mp hb0)
  obtain ⟨d, hd⟩ := (p.map (algebraMap A B)).exists_mul_sq_add_linear_part_eq_eval_add α π
  simp only [derivative_map, eval_map_algebraMap] at hd
  refine ⟨α + π, by rw [map_add, hπ0, add_zero], ?_⟩
  have heval : aeval (α + π) p = π * (aeval α p.derivative + π * (c + d)) := by
    rw [← hd, hb, hc]
    ring
  rw [heval]
  refine (irreducible_mul_isUnit ?_).mpr hπ
  apply (residue_ne_zero_iff_isUnit _).mp
  simpa only [map_add, map_mul, hπ0, zero_mul, add_zero] using hsimple

theorem exists_residue_generator_and_uniformizer
    (A B : Type*) [CommRing A] [IsLocalRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Finite (ResidueField A)] [Finite (ResidueField B)] :
    ∃ γ : B, Algebra.adjoin (ResidueField A) {residue B γ} = ⊤ ∧
      ∃ p : A[X], p.Monic ∧ Irreducible (aeval γ p) := by
  let k := ResidueField A
  let l := ResidueField B
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element_of_finite_top k l
  obtain ⟨α, hα⟩ := residue_surjective (R := B) β
  have hintegral : IsIntegral k β := Algebra.IsIntegral.isIntegral β
  obtain ⟨p, hp, -, hmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (residue_surjective (R := A)) (minpoly k β))
    (minpoly.monic hintegral)
  have hmap (q : A[X]) : residue B (aeval α q) = aeval β (q.map (residue A)) := by
    rw [map_aeval_eq_aeval_map (φ := residue A) (ψ := residue B) rfl, hα]
  have hval : residue B (aeval α p) = 0 := by
    rw [hmap, hp]
    exact minpoly.aeval k β
  have hderiv : residue B (aeval α p.derivative) ≠ 0 := by
    rw [hmap, ← derivative_map, hp]
    exact (Algebra.IsSeparable.isSeparable k β).aeval_derivative_ne_zero (minpoly.aeval k β)
  obtain ⟨γ, hγ, hπ⟩ := exists_residue_eq_and_irreducible_aeval p α hval hderiv
  refine ⟨γ, ?_, p, hmonic, hπ⟩
  rw [hγ, hα, ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    hintegral.isAlgebraic, hβ, IntermediateField.top_toSubalgebra]

/-- Residue generation and a polynomial uniformizer imply integral generation for a finite
extension of local rings with discrete valuation on the top ring. -/
theorem adjoin_eq_top_of_residue_generator_and_uniformizer
    {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    (hmap : (maximalIdeal A).map (algebraMap A B) ≠ ⊥)
    (γ : B) (hγ : Algebra.adjoin (ResidueField A) {residue B γ} = ⊤)
    (p : A[X]) (hπ : Irreducible (aeval γ p)) :
    Algebra.adjoin A {γ} = ⊤ := by
  let C := Algebra.adjoin A ({γ} : Set B)
  let π := aeval γ p
  have hm : maximalIdeal B = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hπC : π ∈ C := by
    change aeval γ p ∈ Algebra.adjoin A {γ}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  have hres (x : B) : ∃ c ∈ C, residue B c = residue B x := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hγ
    obtain ⟨q, hq⟩ := hγ (residue B x)
    obtain ⟨r, rfl⟩ := Polynomial.map_surjective _ (residue_surjective (R := A)) q
    refine ⟨aeval γ r, ?_, ?_⟩
    · change aeval γ r ∈ Algebra.adjoin A {γ}
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨r, rfl⟩
    · rwa [map_aeval_eq_aeval_map (φ := residue A) (ψ := residue B) rfl]
  have happ (n : ℕ) (x : B) : ∃ c ∈ C, π ^ n ∣ x - c := by
    induction n generalizing x with
    | zero =>
      exact ⟨0, C.zero_mem, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, heq⟩ := hres x
      have hxa : x - a ∈ maximalIdeal B := by
        apply (residue_eq_zero_iff _).mp
        rw [map_sub, heq, sub_self]
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hm ▸ hxa)
      obtain ⟨c, hc, d, hd⟩ := ih b
      refine ⟨a + π * c, C.add_mem ha (C.mul_mem hπC hc), d, ?_⟩
      calc
        x - (a + π * c) = (x - a) - π * c := by ring
        _ = π ^ (n + 1) * d := by
          rw [hb, ← mul_sub, hd, pow_succ]
          ring
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hmap hπ
  refine eq_top_iff.mpr <| Submodule.le_of_le_smul_of_le_jacobson_bot
    Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (?_ : ⊤ ≤ C.toSubmodule ⊔ maximalIdeal A • ⊤)
  intro x _
  obtain ⟨c, hc, hd⟩ := happ e x
  rw [Ideal.smul_top_eq_map]
  refine Submodule.mem_sup.mpr ⟨c, hc, x - c, ?_, by ring⟩
  change x - c ∈ (maximalIdeal A).map (algebraMap A B)
  simpa only [he, Ideal.mem_span_singleton] using hd

open Filter Set
open scoped Topology

private theorem moduleFinite_of_compact_of_open_smul
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [TopologicalSpace R] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul R M]
    [CompactSpace R] [CompactSpace M] [T2Space M]
    (a : R) (ha : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0))
    (hopen : IsOpen (Set.range (fun y : M ↦ a • y))) : Module.Finite R M := by
  classical
  let U (m : M) : Set M := (fun x : M ↦ x - m) ⁻¹' Set.range (fun y : M ↦ a • y)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun m ↦ hopen.preimage (continuous_id.sub continuous_const)) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, 0, by simp⟩)
  let N := Submodule.span R (s : Set M)
  have hN : N.FG := ⟨s, rfl⟩
  have hres (x : M) : ∃ r ∈ N, ∃ b : M, x - r = a • b := by
    obtain ⟨r, hr, b, hb⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨r, Submodule.subset_span hr, b, hb.symm⟩
  have happ (n : ℕ) (x : M) : ∃ r ∈ N, ∃ b : M, x - r = a ^ n • b := by
    induction n generalizing x with
    | zero => exact ⟨0, N.zero_mem, x, by simp⟩
    | succ n ih =>
      obtain ⟨r, hr, b, hb⟩ := hres x
      obtain ⟨c, hc, d, hd⟩ := ih b
      refine ⟨r + a • c, N.add_mem hr (N.smul_mem a hc), d, ?_⟩
      calc
        x - (r + a • c) = (x - r) - a • c := by abel
        _ = a ^ (n + 1) • d := by rw [hb, ← smul_sub, hd, smul_smul, pow_succ']
  have hclosed := (Submodule.isCompact_of_fg hN).isClosed
  have heq : N = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hcl : x ∈ closure (N : Set M) := by
      refine mem_closure_iff.mpr fun W hW hx ↦ ?_
      have hsmall : ∀ᶠ r : R in 𝓝 0, ∀ b : M, x - r • b ∈ W := by
        refine (isCompact_univ.eventually_forall_of_forall_eventually
          (P := fun r b ↦ x - r • b ∈ W) fun b _ ↦ ?_).mono (fun _ h b ↦ h b (mem_univ b))
        have hcont : Continuous (fun z : R × M ↦ x - z.1 • z.2) :=
          continuous_const.sub (continuous_fst.smul continuous_snd)
        exact hcont.continuousAt (hW.mem_nhds (by simpa using hx))
      obtain ⟨n, hn⟩ := (ha.eventually hsmall).exists
      obtain ⟨r, hr, b, hb⟩ := happ n x
      refine ⟨r, ?_, hr⟩
      have h := hn b
      simpa only [← hb, sub_sub_cancel] using h
    change x ∈ (N : Set M)
    simpa only [hclosed.closure_eq] using hcl
  exact Module.Finite.of_fg_top (heq ▸ hN)

private theorem valuationSubring_eq_local_integer
    (K : Type*) [Field K] [ValuativeRel K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.Compatible] :
    v.valuationSubring = (ValuativeRel.valuation K).valuationSubring :=
  (Valuation.isEquiv_iff_valuationSubring _ _).mp
    (ValuativeRel.isEquiv v (ValuativeRel.valuation K))

theorem moduleFinite_valuationIntegers
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    [MulArchimedean Γ] [MulArchimedean Δ]
    (vF : Valuation F Γ) (vE : Valuation E Δ)
    [vF.HasExtension vE] [vF.Compatible] [vE.Compatible] :
    Module.Finite vF.valuationSubring vE.valuationSubring := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := IsTopologicalAddGroup.rightUniformSpace E
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  haveI := isUniformAddGroup_of_addCommGroup (G := E)
  letI : Valued F Γ := ⟨vF, vF.is_topological_valuation⟩
  letI : Valued E Δ := ⟨vE, vE.is_topological_valuation⟩
  letI : CompactSpace vF.valuationSubring := by
    rw [valuationSubring_eq_local_integer F vF]
    exact inferInstanceAs (CompactSpace (ValuativeRel.valuation F).integer)
  letI : CompactSpace vE.valuationSubring := by
    rw [valuationSubring_eq_local_integer E vE]
    exact inferInstanceAs (CompactSpace (ValuativeRel.valuation E).integer)
  letI : IsDiscreteValuationRing vF.valuationSubring := by
    rw [valuationSubring_eq_local_integer F vF]
    exact inferInstanceAs (IsDiscreteValuationRing (ValuativeRel.valuation F).integer)
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible vF.valuationSubring
  let aE := algebraMap F E (a : F)
  have haF : vF (a : F) < 1 :=
    (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := vF)).mp ha.not_isUnit
  have haE : vE aE < 1 := (Valuation.HasExtension.val_map_lt_one_iff vF vE _).mpr haF
  have haE0 : aE ≠ 0 := by
    intro h
    apply ha.ne_zero
    apply Subtype.ext
    exact (map_eq_zero_iff _ (algebraMap F E).injective).mp h
  have hpowF : Tendsto (fun n : ℕ ↦ (a : F) ^ n) atTop (𝓝 0) :=
    Valued.tendsto_zero_pow_of_v_lt_one haF
  have hpowE : Tendsto (fun n : ℕ ↦ aE ^ n) atTop (𝓝 0) :=
    Valued.tendsto_zero_pow_of_v_lt_one haE
  have hcomparison (x y : F) :
      ValuativeRel.valuation E (algebraMap F E x) <
        ValuativeRel.valuation E (algebraMap F E y) ↔
      ValuativeRel.valuation F x < ValuativeRel.valuation F y := by
    rw [(ValuativeRel.isEquiv (ValuativeRel.valuation E) vE).lt_iff_lt,
      Valuation.HasExtension.val_map_lt_iff vF vE,
      (ValuativeRel.isEquiv vF (ValuativeRel.valuation F)).lt_iff_lt]
  have hcontinuous : Continuous (algebraMap F E) := by
    apply continuous_of_tendsto_nhds_zero
    refine (IsValuativeTopology.hasBasis_nhds_zero' E).tendsto_right_iff.mpr fun ε hε ↦ ?_
    have hnb : {x | ValuativeRel.valuation E x < ε} ∈ 𝓝 (0 : E) :=
      (IsValuativeTopology.hasBasis_nhds_zero' E).mem_iff.mpr ⟨ε, hε, Set.Subset.rfl⟩
    obtain ⟨n, hn⟩ := (hpowE.eventually hnb).exists
    apply (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mpr
    refine ⟨ValuativeRel.valuation F ((a : F) ^ n), ?_, ?_⟩
    · rw [ne_eq, map_eq_zero]
      exact pow_ne_zero _ (fun h ↦ ha.ne_zero (Subtype.ext h))
    · intro y hy
      apply ((hcomparison y ((a : F) ^ n)).mpr hy).trans
      simpa only [map_pow] using hn
  letI : ContinuousSMul vF.valuationSubring vE.valuationSubring := by
    constructor
    apply continuous_induced_rng.mpr
    have hc : Continuous (fun p : vF.valuationSubring × vE.valuationSubring ↦
        algebraMap F E (p.1 : F) * (p.2 : E)) :=
      (hcontinuous.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    convert hc using 1
    funext p
    exact Algebra.smul_def (p.1 : F) (p.2 : E)
  have hpow : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) :=
    tendsto_subtype_rng.mpr (by simpa using hpowF)
  letI : IsTopologicalRing vE.valuationSubring :=
    inferInstanceAs (IsTopologicalRing vE.integer)
  refine moduleFinite_of_compact_of_open_smul a hpow ?_
  let g := Homeomorph.mulLeft₀ aE haE0
  have hsmul (x : vE.valuationSubring) : ((a • x : vE.valuationSubring) : E) = g x := by
    change (a : F) • (x : E) = algebraMap F E (a : F) * (x : E)
    exact Algebra.smul_def _ _
  have hs : Set.range (fun y : vE.valuationSubring ↦ a • y) =
      Subtype.val ⁻¹' (g '' (vE.integer : Set E)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, (hsmul x).symm⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext ((hsmul ⟨x, hx⟩).trans hxy)⟩
  rw [hs]
  exact (g.isOpenMap _ (Valued.isOpen_integer E)).preimage continuous_subtype_val

/-- The integral primitive-element theorem for a finite extension of local fields, in the
integer-ring formulation used for the different. -/
private theorem exists_integer_adjoin_eq_top_aux
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    [MulArchimedean Γ] [MulArchimedean Δ]
    (vF : Valuation F Γ) (vE : Valuation E Δ)
    [vF.HasExtension vE] [vF.Compatible] [vE.Compatible] :
    ∃ γ : vE.valuationSubring, Algebra.adjoin vF.valuationSubring {γ} = ⊤ := by
  letI : IsDiscreteValuationRing vF.valuationSubring := by
    rw [valuationSubring_eq_local_integer F vF]
    exact inferInstanceAs (IsDiscreteValuationRing (ValuativeRel.valuation F).integer)
  letI : IsDiscreteValuationRing vE.valuationSubring := by
    rw [valuationSubring_eq_local_integer E vE]
    exact inferInstanceAs (IsDiscreteValuationRing (ValuativeRel.valuation E).integer)
  letI : Finite (ResidueField vF.valuationSubring) := by
    rw [valuationSubring_eq_local_integer F vF]
    exact inferInstanceAs (Finite (ResidueField (ValuativeRel.valuation F).integer))
  letI : Finite (ResidueField vE.valuationSubring) := by
    rw [valuationSubring_eq_local_integer E vE]
    exact inferInstanceAs (Finite (ResidueField (ValuativeRel.valuation E).integer))
  letI := moduleFinite_valuationIntegers vF vE
  obtain ⟨γ, hγ, p, -, hπ⟩ := exists_residue_generator_and_uniformizer
    vF.valuationSubring vE.valuationSubring
  refine ⟨γ, adjoin_eq_top_of_residue_generator_and_uniformizer ?_ γ hγ p hπ⟩
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_irreducible vF.valuationSubring
  have hbmem : b ∈ maximalIdeal vF.valuationSubring :=
    (mem_maximalIdeal b).mpr hb.not_isUnit
  intro hmap
  have hzero : algebraMap vF.valuationSubring vE.valuationSubring b = 0 := by
    have hmem := Ideal.mem_map_of_mem (algebraMap vF.valuationSubring vE.valuationSubring) hbmem
    rwa [hmap, Ideal.mem_bot] at hmem
  have hfield : algebraMap F E (b : F) = 0 := congrArg Subtype.val hzero
  exact hb.ne_zero (Subtype.ext ((map_eq_zero_iff _ (algebraMap F E).injective).mp hfield))

/-- The integral primitive element theorem with the normalized integer-valued valuations. -/
theorem exists_integer_adjoin_eq_top
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰)
    [vF.HasExtension vE] [vF.Compatible] [vE.Compatible] :
    ∃ γ : vE.valuationSubring, Algebra.adjoin vF.valuationSubring {γ} = ⊤ :=
  exists_integer_adjoin_eq_top_aux vF vE

section Canonical
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

/-- Finite generation of the ring of integers over the base ring of integers, for
the canonical valuations used to define the different and ramification groups. -/
theorem moduleFinite_canonical_integer :
    Module.Finite (ValuativeRel.valuation F).valuationSubring
      (ValuativeRel.valuation E).valuationSubring := by
  letI := ValuativeRel.isRankLeOne_iff_mulArchimedean.mp (inferInstance : ValuativeRel.IsRankLeOne F)
  letI := ValuativeRel.isRankLeOne_iff_mulArchimedean.mp (inferInstance : ValuativeRel.IsRankLeOne E)
  exact moduleFinite_valuationIntegers (ValuativeRel.valuation F) (ValuativeRel.valuation E)

/-- Monogenicity for the canonical rings of integers in the local different formula. -/
theorem exists_adjoin_eq_top_canonical_integer :
    ∃ γ : (ValuativeRel.valuation E).valuationSubring,
      Algebra.adjoin (ValuativeRel.valuation F).valuationSubring {γ} = ⊤ := by
  letI := ValuativeRel.isRankLeOne_iff_mulArchimedean.mp (inferInstance : ValuativeRel.IsRankLeOne F)
  letI := ValuativeRel.isRankLeOne_iff_mulArchimedean.mp (inferInstance : ValuativeRel.IsRankLeOne E)
  exact exists_integer_adjoin_eq_top_aux (ValuativeRel.valuation F) (ValuativeRel.valuation E)

end Canonical

theorem exists_integer_adjoin_eq_valuationSubring
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰)
    [vF.HasExtension vE] [vF.Compatible] [vE.Compatible] :
    ∃ γ : vE.valuationSubring,
      (Algebra.adjoin vF.valuationSubring ({(γ : E)} : Set E)).toSubring =
        vE.valuationSubring.toSubring := by
  obtain ⟨γ, hγ⟩ := exists_integer_adjoin_eq_top vF vE
  let i := IsScalarTower.toAlgHom vF.valuationSubring vE.valuationSubring E
  have h := congrArg (Subalgebra.map i) hγ
  rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top] at h
  refine ⟨γ, ?_⟩
  change (Algebra.adjoin vF.valuationSubring ({i γ} : Set E)).toSubring = _
  rw [h]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

end NumberField.LocalField
