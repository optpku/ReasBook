/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Corollary_11_20_Ramification
public import NumberFields_Keune_2023.Ch11.Proposition_11_24
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # Lemma 11.10 · Keune, *Number Fields* -/

@[expose] public section

open scoped WithZero
open IsLocalRing IsDedekindDomain Polynomial
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace NumberField.LocalField

theorem cyclotomic_primeTo_residueChar
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰)
    [vF.HasExtension vE] [vF.Compatible] [vE.Compatible]
    (p m : ℕ) [Fact p.Prime] [CharP (ResidueField vF.valuationSubring) p]
    [IsCyclotomicExtension {m} F E] (hm : 0 < m) (hpm : ¬ p ∣ m)
    (ζ : E) (hζ : IsPrimitiveRoot ζ m) :
    (Algebra.adjoin vF.valuationSubring ({ζ} : Set E)).toSubring =
        vE.valuationSubring.toSubring ∧
      IsUnramifiedLocalExtension vF vE ∧ IsCyclic Gal(E/F) ∧
      ∃ e : Gal(E/F) ≃* Gal(ResidueField vE.valuationSubring/ResidueField vF.valuationSubring),
        ∀ (σ : Gal(E/F)) (x : vE.valuationSubring),
          ∃ y : vE.valuationSubring, (y : E) = σ (x : E) ∧
            e σ (residue _ x) = residue _ y := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  let A := vF.valuationSubring
  let B := vE.valuationSubring
  letI : IsDiscreteValuationRing A := by
    change IsDiscreteValuationRing vF.valuationSubring
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv vF (ValuativeRel.valuation F))]
    infer_instance
  letI : IsDiscreteValuationRing B := by
    change IsDiscreteValuationRing vE.valuationSubring
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv vE (ValuativeRel.valuation E))]
    infer_instance
  letI : Module.Finite A B := moduleFinite_valuationIntegers vF vE
  letI : Module.IsTorsionFree A B := inferInstanceAs (Module.IsTorsionFree vF.integer vE.integer)
  letI : IsFractionRing A F := inferInstanceAs (IsFractionRing vF.integer F)
  letI : IsFractionRing B E := inferInstanceAs (IsFractionRing vE.integer E)
  letI : IsIntegralClosure B A E := IsIntegralClosure.of_isIntegrallyClosedIn
  letI : IsGalois F E := IsCyclotomicExtension.isGalois {m} F E
  letI : Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
    let e₁ := FractionRing.algEquiv A F
    let e₂ := FractionRing.algEquiv B E
    apply (Algebra.IsSeparable.iff_of_equiv_equiv e₁.toRingEquiv e₂.toRingEquiv ?_).mpr inferInstance
    apply IsFractionRing.ringHom_ext (A := A)
    intro z
    change algebraMap F E (e₁ (algebraMap A (FractionRing A) z)) =
      e₂ (algebraMap (FractionRing A) (FractionRing B) (algebraMap A (FractionRing A) z))
    rw [e₁.commutes, ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B),
      IsScalarTower.algebraMap_apply A B (FractionRing B), e₂.commutes,
      ← IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A F E]
  have hmA : IsUnit (m : A) := (residue_ne_zero_iff_isUnit _).mp (by
    rw [map_natCast]
    exact fun h => hpm ((CharP.cast_eq_zero_iff (ResidueField A) p m).mp h))
  have hmB : IsUnit (m : B) := by simpa using hmA.map (algebraMap A B)
  have hxval : vE ζ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (show 0 ≤ vE ζ from bot_le) hm.ne').mp
    rw [← map_pow, hζ.pow_eq_one, map_one]
  let x : B := ⟨ζ, hxval.le⟩
  have hxp : x ^ m = 1 := Subtype.ext hζ.pow_eq_one
  have hxu : IsUnit x := (Valuation.integer.integers vE).isUnit_iff_valuation_eq_one.mpr hxval
  have hxgen : Algebra.adjoin F {algebraMap B E x} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  let f : A[X] := X^m - C 1
  have hf : aeval x f = 0 := by simp [f,hxp]
  have hfu : IsUnit (aeval x f.derivative) := by
    simp only [f, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
      map_mul, aeval_X, map_pow, map_natCast]
    exact hmB.mul (hxu.pow _)
  have hmu : IsUnit (aeval x (minpoly A x).derivative) := by
    obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegralClosure.isIntegral A E x) hf
    rw [hg, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at hfu
    exact ((Commute.all _ _).isUnit_mul_iff.mp hfu).1
  have hcd := conductor_mul_differentIdeal A F E x hxgen
  rw [Ideal.span_singleton_eq_top.mpr hmu] at hcd
  have hc : conductor A x = ⊤ := top_unique (by rw [← hcd]; exact Ideal.mul_le_right)
  have hd : differentIdeal A B = ⊤ := top_unique (by rw [← hcd]; exact Ideal.mul_le_left)
  have hB : Algebra.adjoin A {x} = ⊤ := adjoin_eq_top_of_conductor_eq_top hc
  have hinr : IsUnramifiedLocalExtension vF vE := by
    intro q hq hqp
    letI : q.IsPrime := hq
    letI : q.LiesOver (maximalIdeal A) := hqp
    have hl : Algebra.IsUnramifiedAt A q := by
      apply (not_dvd_differentIdeal_iff (A := A) (B := B)).mp
      rw [hd, Ideal.dvd_iff_le]
      exact fun h => hq.ne_top (top_unique h)
    letI : Algebra.IsUnramifiedAt A q := hl
    have heram : q.ramificationIdx A = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
    refine ⟨heram,?_⟩
    have hpbot : maximalIdeal A ≠ ⊥ := by
      obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
      intro h
      have hmem := (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
      rw [h, Ideal.mem_bot] at hmem
      exact hπ.ne_zero hmem
    have allEq (r : (maximalIdeal A).primesOver B) : r.1 = maximalIdeal B := by
      haveI : r.1.IsPrime := r.2.1
      haveI : r.1.LiesOver (maximalIdeal A) := r.2.2
      have hrbot : r.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hpbot r.2
      exact IsLocalRing.eq_maximalIdeal (r.2.1.isMaximal hrbot)
    let r₀ : (maximalIdeal A).primesOver B := ⟨q,hq,hqp⟩
    letI : Unique ((maximalIdeal A).primesOver B) :=
      ⟨⟨r₀⟩, fun r => Subtype.ext ((allEq r).trans (allEq r₀).symm)⟩
    letI : Module.Flat A B := inferInstance
    have hh := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal A) B
    rw [Fintype.sum_unique] at hh
    have hdefault : (default : (maximalIdeal A).primesOver B) = r₀ := Subsingleton.elim _ _
    rw [hdefault] at hh
    change q.ramificationIdx A * q.inertiaDeg A = Module.finrank A B at hh
    rw [heram,one_mul] at hh
    rw [Algebra.IsAlgebraic.finrank_of_isFractionRing A F B E]
    exact hh
  have hs : (Algebra.adjoin A ({ζ} : Set E)).toSubring = B.toSubring := by
    have hh := congrArg (Subalgebra.map (IsScalarTower.toAlgHom A B E)) hB
    rw [AlgHom.map_adjoin_singleton] at hh
    change (Algebra.adjoin A {ζ}) = _ at hh
    rw [hh]
    ext y
    change (∃ b ∈ (⊤ : Subalgebra A B), algebraMap B E b = y) ↔ y ∈ B
    constructor
    · rintro ⟨b, _, rfl⟩; exact b.property
    · intro hy; exact ⟨⟨y,hy⟩,trivial,rfl⟩
  let rest := galRestrict A F E B
  let red : Gal(E/F) →* Gal(ResidueField B/ResidueField A) :=
    { toFun := fun σ => ResidueField.mapAlgEquiv' (rest σ)
      map_one' := by
        ext y
        obtain ⟨z,rfl⟩ := residue_surjective y
        simp
      map_mul' := by
        intro σ τ
        ext y
        obtain ⟨z,rfl⟩ := residue_surjective y
        simp [map_mul, rest] }
  have hinj : Function.Injective red := by
    intro σ τ h
    have hr : residue B (rest σ x) = residue B (rest τ x) := by
      have := congrArg (fun φ : Gal(ResidueField B/ResidueField A) => φ (residue B x)) h
      simpa [red] using this
    have he : rest σ x = rest τ x := by
      apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := X^m-C 1)
      · simp [← map_pow, hxp]
      · simp [← map_pow, hxp]
      · rw [← residue_ne_zero_iff_isUnit, map_sub, hr, sub_self]; simp
      · simp only [derivative_sub, derivative_C, sub_zero, derivative_X_pow,
          eval_mul, eval_C, eval_pow, eval_X]
        exact hmB.mul ((hxu.map (rest σ)).pow _)
    have heq : σ.toAlgHom = τ.toAlgHom := by
      refine AlgHom.ext_of_adjoin_eq_top hxgen ?_
      rintro _ (rfl : _ = _)
      exact (algebraMap_galRestrict_apply A σ x).symm.trans
        ((congrArg (algebraMap B E) he).trans (algebraMap_galRestrict_apply A τ x))
    exact AlgEquiv.ext (fun z => congrArg (fun f : E →ₐ[F] E => f z) heq)
  letI : Finite (ResidueField B) := by
    change Finite (ResidueField vE.valuationSubring)
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv vE (ValuativeRel.valuation E))]
    exact inferInstanceAs (Finite (ResidueField (ValuativeRel.valuation E).integer))
  have hcard : Nat.card Gal(E/F) = Nat.card Gal(ResidueField B/ResidueField A) := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank]
    have hi := (hinr (maximalIdeal B) inferInstance inferInstance).2
    rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A) (maximalIdeal B)] at hi
    exact hi.symm
  have hsur : Function.Surjective red := by
    letI := Fintype.ofFinite Gal(E/F)
    letI := Fintype.ofFinite Gal(ResidueField B/ResidueField A)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    by_contra hn
    exact (Fintype.card_lt_of_injective_not_surjective red hinj hn).ne hcard
  let e := MulEquiv.ofBijective red ⟨hinj,hsur⟩
  refine ⟨hs, hinr, isCyclic_of_injective red hinj, e, ?_⟩
  intro σ z
  exact ⟨rest σ z, algebraMap_galRestrict_apply A σ z, rfl⟩

end NumberField.LocalField
