/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Theorem 10.41 · Keune, *Number Fields* -/

@[expose] public section

open scoped Valued WithZero

noncomputable section

universe u v

namespace Valuation

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Valued F ℤᵐ⁰] [Valued E ℤᵐ⁰] [CompleteSpace F] [CompleteSpace E]
  [(Valued.v : Valuation F ℤᵐ⁰).IsRankOneDiscrete]
  [(Valued.v : Valuation E ℤᵐ⁰).IsRankOneDiscrete]
  [(Valued.v : Valuation F ℤᵐ⁰).HasExtension (Valued.v : Valuation E ℤᵐ⁰)]

open scoped Pointwise Topology
open IsLocalRing Filter Module

private instance valuationIntegerDVR {K : Type*} [Field K] [Valued K ℤᵐ⁰]
    [(Valued.v : Valuation K ℤᵐ⁰).IsRankOneDiscrete] : IsDiscreteValuationRing 𝒪[K] :=
  Valuation.valuationSubring_isDiscreteValuationRing (Valued.v : Valuation K ℤᵐ⁰)

private theorem integer_adic {K : Type*} [Field K] [Valued K ℤᵐ⁰]
    [(Valued.v : Valuation K ℤᵐ⁰).IsRankOneDiscrete] :
    IsAdic (maximalIdeal 𝒪[K]) := by
  let v : Valuation K ℤᵐ⁰ := Valued.v
  letI : v.IsRankOneDiscrete := ‹(Valued.v : Valuation K ℤᵐ⁰).IsRankOneDiscrete›
  letI : IsDiscreteValuationRing v.integer := Valuation.valuationSubring_isDiscreteValuationRing v
  let π : v.Uniformizer := Classical.choice inferInstance
  have hπ : Irreducible π.val := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 π.is_generator
  rw [isAdic_iff]
  constructor
  · intro n
    rw [hπ.maximalIdeal_pow_eq_setOf_le_v_coe_pow v n]
    have hnon : v.restrict ((π.val : K)^n) ≠ 0 := by
      exact (map_ne_zero _).mpr (pow_ne_zero _ π.2.ne_zero)
    have h := (Valued.isOpen_closedBall K hnon).preimage (continuous_subtype_val : Continuous ((↑) : 𝒪[K] → K))
    simpa only [v, Set.preimage_setOf_eq, Valuation.restrict_le_iff_le_embedding,
      ← map_pow, Valuation.embedding_restrict, map_pow] using h
  · intro s hs
    have hb := (Valued.hasBasis_nhds_zero K ℤᵐ⁰).comap ((↑) : 𝒪[K] → K)
    have hnh : (𝓝 (0 : 𝒪[K])) = Filter.comap ((↑) : 𝒪[K] → K) (𝓝 (0:K)) := nhds_subtype_eq_comap
    rw [← hnh] at hb
    obtain ⟨γ,_,hγ⟩ := hb.mem_iff.mp hs
    obtain ⟨n,hn⟩ := exists_pow_lt₀ π.2.val_lt_one
      (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding (f := (.ofClass v))) γ)
    refine ⟨n,fun x hx => hγ ?_⟩
    rw [hπ.maximalIdeal_pow_eq_setOf_le_v_coe_pow v n] at hx
    change v.restrict (x : K) < (γ : _)
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt hx hn

private theorem integer_precomplete {K : Type*} [Field K] [Valued K ℤᵐ⁰] [CompleteSpace K]
    [(Valued.v : Valuation K ℤᵐ⁰).IsRankOneDiscrete] :
    IsPrecomplete (maximalIdeal 𝒪[K]) 𝒪[K] := by
  haveI : IsClosed (𝒪[K] : Set K) := Valued.isClosed_valuationSubring K
  letI : IsUniformAddGroup 𝒪[K] := IsUniformAddGroup.comap (𝒪[K]).toAddSubgroup.subtype
  letI : CompleteSpace 𝒪[K] := IsClosed.completeSpace_coe
  exact (integer_adic (K:=K)).isPrecomplete_iff.mpr inferInstance

private theorem pi_precomplete {R ι : Type*} [CommRing R] (p : Ideal R)
    (a : R) (ha : p = Ideal.span {a}) [IsPrecomplete p R] : IsPrecomplete p (ι → R) := by
  classical
  have hcoord (n : ℕ) (x : ι → R) :
      x ∈ p^n • (⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ p^n := by
    rw [ha,Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top,true_and,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y,rfl⟩ i
      exact ⟨y i,rfl⟩
    · intro h
      choose y hy using h
      exact ⟨y,funext fun i => (hy i).symm⟩
  rw [isPrecomplete_iff]
  intro f hf
  have h i : ∃ L : R, ∀ n, f n i - L ∈ p^n := by
    have hp := IsPrecomplete.prec (I := p) (M := R) inferInstance (f := fun n => f n i) (by
      intro m n hmn
      simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using
        (hcoord m (f m - f n)).mp (SModEq.sub_mem.mp (hf hmn)) i)
    simpa [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] using hp
  choose L hL using h
  exact ⟨L,fun n => SModEq.sub_mem.mpr ((hcoord n _).2 (fun i => hL i n))⟩

local notation "𝔭" => maximalIdeal 𝒪[F]
local notation "𝔮" => maximalIdeal 𝒪[E]

private theorem map_uniformizer_eq_pow
    (π : (Valued.v : Valuation F ℤᵐ⁰).Uniformizer)
    (ρ : (Valued.v : Valuation E ℤᵐ⁰).Uniformizer) : ∃ n : ℕ, 0 < n ∧
    Ideal.map (algebraMap 𝒪[F] 𝒪[E]) 𝔭 = 𝔮^n ∧
    (Valued.v : Valuation E ℤᵐ⁰) (algebraMap F E (π.val : F)) =
      ((Valued.v : Valuation E ℤᵐ⁰) (ρ.val : E)) ^ n := by
  let r := algebraMap 𝒪[F] 𝒪[E] π.val
  have hr : r ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪[F] 𝒪[E])).2
    (by intro H; exact π.ne_zero (congrArg Subtype.val H))
  obtain ⟨n,u,hu⟩ := Valuation.exists_pow_Uniformizer hr ρ
  let u' : (𝒪[E])ˣ := u
  have hu' : r = (ρ.val : 𝒪[E]) ^ n * u'.val := Subtype.ext hu
  have hn : n ≠ 0 := by
    intro H
    have : IsUnit r := by simpa [hu',H] using u'.isUnit
    exact π.2.not_isUnit ((isUnit_map_iff (algebraMap 𝒪[F] 𝒪[E]) _).mp this)
  refine ⟨n, Nat.pos_of_ne_zero hn,?_,?_⟩
  · have hπ : 𝔭 = Ideal.span {(π.val : 𝒪[F])} := π.is_generator
    have hρ : 𝔮^n = Ideal.span {(ρ.val : 𝒪[E])^n} := Valuation.pow_Uniformizer_is_pow_generator ρ n
    rw [hπ,Ideal.map_span,Set.image_singleton,hρ]
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact (show Associated ((ρ.val : 𝒪[E])^n) r from ⟨u',hu'.symm⟩).symm
  · have hvu : (Valued.v : Valuation E ℤᵐ⁰) (u'.val : E) = 1 :=
      (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)).mp u'.isUnit
    change (Valued.v : Valuation E ℤᵐ⁰) (r : E) = _
    rw [hu',Subring.coe_mul,Subring.coe_pow,map_mul,map_pow,hvu,mul_one]

private theorem map_maximalIdeal_eq_pow : ∃ n : ℕ, 0 < n ∧
    Ideal.map (algebraMap 𝒪[F] 𝒪[E]) 𝔭 = 𝔮^n := by
  let π : (Valued.v : Valuation F ℤᵐ⁰).Uniformizer := Classical.choice inferInstance
  let ρ : (Valued.v : Valuation E ℤᵐ⁰).Uniformizer := Classical.choice inferInstance
  obtain ⟨n,hn,h,_⟩ := map_uniformizer_eq_pow π ρ
  exact ⟨n,hn,h⟩

private theorem ramificationIdx_eq_of_map_pow {n : ℕ}
    (he : Ideal.map (algebraMap 𝒪[F] 𝒪[E]) 𝔭 = 𝔮 ^ n) : Ideal.ramificationIdx' 𝔭 𝔮 = n := by
  apply Ideal.ramificationIdx'_spec he.le
  rw [he]
  exact (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field 𝒪[E]) n).not_ge

private theorem maxIdeal_map_eq_ramificationIdx_pow :
    Ideal.map (algebraMap 𝒪[F] 𝒪[E]) 𝔭 = 𝔮 ^ Ideal.ramificationIdx' 𝔭 𝔮 := by
  obtain ⟨n,hn,he⟩ := map_maximalIdeal_eq_pow (F:=F) (E:=E)
  have hh := ramificationIdx_eq_of_map_pow he
  rw [hh,he]

attribute [local instance] Ideal.Quotient.field

private theorem finite_integer (hf : Module.Finite 𝓀[F] 𝓀[E]) : Module.Finite 𝒪[F] 𝒪[E] := by
  classical
  let R := ↥𝒪[F]
  let S := ↥𝒪[E]
  let e := Ideal.ramificationIdx' 𝔭 𝔮
  have hmap := maxIdeal_map_eq_ramificationIdx_pow (F:=F) (E:=E)
  have hne : e ≠ 0 := by
    intro hz
    have ht : Ideal.map (algebraMap R S) 𝔭 = ⊤ := by simpa [e,hz] using hmap
    have hle : Ideal.map (algebraMap R S) 𝔭 ≤ 𝔮 := Ideal.map_le_iff_le_comap.mpr (le_of_eq (Ideal.over_def 𝔮 𝔭))
    rw [ht] at hle
    exact Ideal.IsPrime.ne_top' (top_unique hle)
  letI : NeZero (Ideal.ramificationIdx' 𝔭 𝔮) := ⟨hne⟩
  letI : Algebra (R ⧸ 𝔭) (S ⧸ 𝔮) := Ideal.Quotient.algebraQuotientOfRamificationIdxNeZero 𝔭 𝔮
  have hr := Ideal.rank_prime_pow_ramificationIdx 𝔭 𝔮 (IsDiscreteValuationRing.not_a_field S) hne
  have hfd : Module.Finite (R ⧸ 𝔭) (S ⧸ 𝔮^e) := by
    have hfd0 : Module.Finite (R ⧸ 𝔭) (S ⧸ 𝔮) := hf
    exact (Module.finite_iff_of_rank_eq_nsmul hne hr).mpr hfd0
  letI : Module.Finite (R ⧸ 𝔭) (S ⧸ 𝔮^e) := hfd
  letI : IsScalarTower R (R ⧸ 𝔭) (S ⧸ 𝔮^e) := IsScalarTower.of_algebraMap_eq fun x => rfl
  have hfd' : Module.Finite R (S ⧸ 𝔮^e) := Module.Finite.trans (R := R) (R ⧸ 𝔭) (S ⧸ 𝔮^e)
  let Q : Submodule R S := 𝔭 • ⊤
  have hQ : Q = Submodule.restrictScalars R (𝔮^e : Ideal S) := by
    rw [show Q = 𝔭 • ⊤ from rfl, Ideal.smul_top_eq_map,hmap]
  have hfd'' : Module.Finite R (S ⧸ Q) := by
    rw [hQ]
    exact hfd'
  obtain ⟨k,b,hb⟩ := Module.Finite.exists_fin (R:=R) (M:=S ⧸ Q)
  choose a ha using fun i => (Submodule.Quotient.mk_surjective Q) (b i)
  let f : (Fin k → R) →ₗ[R] S := ∑ i : Fin k, (LinearMap.proj i).smulRight (a i)
  have hsurj : Function.Surjective (Q.mkQ ∘ₗ f) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    simpa [f,LinearMap.sum_apply,Pi.single_apply] using ha i
  letI : IsPrecomplete 𝔭 R := integer_precomplete (K:=F)
  let π : (Valued.v : Valuation F ℤᵐ⁰).Uniformizer := Classical.choice inferInstance
  letI : IsPrecomplete 𝔭 (Fin k → R) := pi_precomplete 𝔭 π.val π.is_generator
  letI : IsHausdorff 𝔭 S := IsHausdorff.of_map (J := 𝔮)
    (Ideal.map_le_iff_le_comap.mpr (le_of_eq (Ideal.over_def 𝔮 𝔭)))
  exact Module.Finite.of_surjective f (surjective_of_mkQ_comp_surjective hsurj)

/-- A complete discretely valued extension with finite residue degree has a finite
module of integers over the base valuation ring. -/
theorem finite_integer_of_finite_residueField (hf : Module.Finite 𝓀[F] 𝓀[E]) :
    Module.Finite 𝒪[F] 𝒪[E] := finite_integer hf

private theorem normalized_uniformizer_val {K : Type*} [Field K] [Valued K ℤᵐ⁰]
    [(Valued.v : Valuation K ℤᵐ⁰).IsRankOneDiscrete]
    (hK : Function.Surjective (Valued.v : Valuation K ℤᵐ⁰))
    (π : (Valued.v : Valuation K ℤᵐ⁰).Uniformizer) :
    (Valued.v : Valuation K ℤᵐ⁰) (π.val : K) = WithZero.exp (-1 : ℤ) := by
  rw [IsUniformizer.iff.mp π.2, IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective hK]
  rfl

private theorem normalized_val_map_pow
    (hvF : Function.Surjective (Valued.v : Valuation F ℤᵐ⁰))
    (hvE : Function.Surjective (Valued.v : Valuation E ℤᵐ⁰)) (x : F) :
    (Valued.v : Valuation E ℤᵐ⁰) (algebraMap F E x) =
      ((Valued.v : Valuation F ℤᵐ⁰) x) ^ Ideal.ramificationIdx' 𝔭 𝔮 := by
  let vF : Valuation F ℤᵐ⁰ := Valued.v
  let vE : Valuation E ℤᵐ⁰ := Valued.v
  letI : vF.IsRankOneDiscrete := ‹(Valued.v : Valuation F ℤᵐ⁰).IsRankOneDiscrete›
  letI : vE.IsRankOneDiscrete := ‹(Valued.v : Valuation E ℤᵐ⁰).IsRankOneDiscrete›
  letI : vF.HasExtension vE := ‹(Valued.v : Valuation F ℤᵐ⁰).HasExtension (Valued.v : Valuation E ℤᵐ⁰)›
  let π : (Valued.v : Valuation F ℤᵐ⁰).Uniformizer := Classical.choice inferInstance
  let ρ : (Valued.v : Valuation E ℤᵐ⁰).Uniformizer := Classical.choice inferInstance
  obtain ⟨n,hn,hmap,hval⟩ := map_uniformizer_eq_pow π ρ
  have hidx := ramificationIdx_eq_of_map_pow hmap
  rw [hidx]
  have hπ : vF (π.val : F) = WithZero.exp (-1 : ℤ) := normalized_uniformizer_val hvF π
  have hρ : vE (ρ.val : E) = WithZero.exp (-1 : ℤ) := normalized_uniformizer_val hvE ρ
  have hval' : vE (algebraMap F E (π.val : F)) = (vF (π.val : F))^n := by
    change vE (algebraMap F E (π.val : F)) = (vE (ρ.val : E))^n at hval
    rw [hval,hρ,hπ]
  by_cases hx : x = 0
  · simp [hx, Nat.ne_of_gt hn]
  have hxv : vF x ≠ 0 := (map_ne_zero vF).mpr hx
  have hmem : vF x ∈ Set.range vF \ {0} := ⟨⟨x,rfl⟩, hxv⟩
  rw [← IsRankOneDiscrete.generator_zpowers_eq_range F vF] at hmem
  obtain ⟨z,hz,hzeq⟩ := hmem
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hxk : vF x = (vF (π.val : F))^k := by
    rw [← hzeq,← hk,Units.val_zpow_eq_zpow_val]
    rw [show vF (π.val : F) = (IsRankOneDiscrete.generator vF : ℤᵐ⁰) from IsUniformizer.iff.mp π.2]
  have hEq : vE (algebraMap F E x) = vE (algebraMap F E ((π.val : F)^k)) :=
    (HasExtension.val_map_eq_iff vF vE _ _).2 (by rw [map_zpow₀,hxk])
  change vE (algebraMap F E x) = (vF x)^n
  rw [hEq, map_zpow₀, map_zpow₀, hval',hxk, ← zpow_natCast (vF (π.val : F)) n,
    ← zpow_natCast (vF (π.val : F) ^ k) n, ← zpow_mul, ← zpow_mul]
  congr 1
  ring

private theorem normalized_ramificationIdx
    (hvF : Function.Surjective (Valued.v : Valuation F ℤᵐ⁰))
    (hvE : Function.Surjective (Valued.v : Valuation E ℤᵐ⁰)) (e : ℕ)
    (he : ∀ x : F, (Valued.v : Valuation E ℤᵐ⁰) (algebraMap F E x) =
      ((Valued.v : Valuation F ℤᵐ⁰) x)^e) : Ideal.ramificationIdx' 𝔭 𝔮 = e := by
  let π : (Valued.v : Valuation F ℤᵐ⁰).Uniformizer := Classical.choice inferInstance
  have h := normalized_val_map_pow hvF hvE (π.val : F)
  rw [he] at h
  exact ((pow_right_injective₀ π.2.val_pos (ne_of_lt π.2.val_lt_one)) h).symm

theorem free_integer_of_isCompleteDiscrete
    (hf : Module.Finite 𝓀[F] 𝓀[E])
    (hvF : Function.Surjective (Valued.v : Valuation F ℤᵐ⁰))
    (hvE : Function.Surjective (Valued.v : Valuation E ℤᵐ⁰)) (e : ℕ)
    (he : ∀ x : F,
      (Valued.v : Valuation E ℤᵐ⁰) (algebraMap F E x)
        = ((Valued.v : Valuation F ℤᵐ⁰) x) ^ e) :
    Module.Free 𝒪[F] 𝒪[E] ∧
      Module.finrank 𝒪[F] 𝒪[E] = e * Module.finrank 𝓀[F] 𝓀[E] :=
  by
    letI : Module.Finite 𝒪[F] 𝒪[E] := finite_integer hf
    refine ⟨inferInstance, ?_⟩
    have hi : Ideal.inertiaDeg' 𝔭 𝔮 = Module.finrank 𝓀[F] 𝓀[E] := Ideal.inertiaDeg'_algebraMap 𝔭 𝔮
    have hdegree := Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing 𝒪[E] F E (p:=𝔭)
      (IsDiscreteValuationRing.not_a_field 𝒪[F])
    rw [normalized_ramificationIdx hvF hvE e he,hi] at hdegree
    rw [hdegree]
    exact (Algebra.IsAlgebraic.finrank_of_isFractionRing 𝒪[F] F 𝒪[E] E).symm

theorem finrank_eq_mul_residueField_finrank
    (hf : Module.Finite 𝓀[F] 𝓀[E])
    (hvF : Function.Surjective (Valued.v : Valuation F ℤᵐ⁰))
    (hvE : Function.Surjective (Valued.v : Valuation E ℤᵐ⁰)) (e : ℕ)
    (he : ∀ x : F,
      (Valued.v : Valuation E ℤᵐ⁰) (algebraMap F E x)
        = ((Valued.v : Valuation F ℤᵐ⁰) x) ^ e) :
    Module.finrank F E = e * Module.finrank 𝓀[F] 𝓀[E] :=
  by
    letI : Module.Finite 𝒪[F] 𝒪[E] := finite_integer hf
    have hi : Ideal.inertiaDeg' 𝔭 𝔮 = Module.finrank 𝓀[F] 𝓀[E] := Ideal.inertiaDeg'_algebraMap 𝔭 𝔮
    have h := Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing 𝒪[E] F E (p:=𝔭)
      (IsDiscreteValuationRing.not_a_field 𝒪[F])
    rwa [normalized_ramificationIdx hvF hvE e he,hi,eq_comm] at h

theorem finrank_eq_ramificationIdx'_mul_inertiaDeg'
    (hf : Module.Finite 𝓀[F] 𝓀[E]) :
    Module.finrank F E =
      Ideal.ramificationIdx' 𝓂[F] 𝓂[E] * Ideal.inertiaDeg' 𝓂[F] 𝓂[E] :=
  by
    letI : Module.Finite 𝒪[F] 𝒪[E] := finite_integer hf
    exact (Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing 𝒪[E] F E (p:=𝔭)
      (IsDiscreteValuationRing.not_a_field 𝒪[F])).symm

theorem inertiaDeg'_eq_finrank_residueField
    (hf : Module.Finite 𝓀[F] 𝓀[E]) :
    Ideal.inertiaDeg' 𝓂[F] 𝓂[E] = Module.finrank 𝓀[F] 𝓀[E] :=
  Ideal.inertiaDeg'_algebraMap 𝔭 𝔮

theorem algebraMap_valuation_eq_pow_ramificationIdx'
    (hvF : Function.Surjective (Valued.v : Valuation F ℤᵐ⁰))
    (hvE : Function.Surjective (Valued.v : Valuation E ℤᵐ⁰)) :
    ∀ x : F,
      (Valued.v : Valuation E ℤᵐ⁰) (algebraMap F E x)
        = ((Valued.v : Valuation F ℤᵐ⁰) x) ^ Ideal.ramificationIdx' 𝓂[F] 𝓂[E] :=
  normalized_val_map_pow hvF hvE

end Valuation
