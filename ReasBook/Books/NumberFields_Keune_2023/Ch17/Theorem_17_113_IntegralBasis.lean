/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_77
public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Inertia
public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public noncomputable section
universe u v
open scoped BigOperators
open IntermediateField IsLocalRing Module UniqueFactorizationMonoid
namespace NumberField.Ramification.LocalFormula
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]
open NumberFieldText.Ch17 Restriction
variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsGalois F E]

open scoped nonZeroDivisors
section
variable {A B : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [CommRing B] [Algebra A B]

set_option maxHeartbeats 620000 in
lemma discr_span (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra B L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsIntegralClosure B A L]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Basis ι A B) (d : A)
    (hd : algebraMap A K d = Algebra.discr K (fun i => algebraMap B L (b i))) :
    Ideal.discriminant A K L = Ideal.span {d} := by
  letI := IsIntegralClosure.isLocalization A K L B
  let b' := b.localizationLocalization K A⁰ L
  have h : algebraMap A K d = Algebra.discr K b' := by
    rw [show (⇑(b.localizationLocalization K A⁰ L)) =
        (fun i => algebraMap B L (b i)) from funext (Basis.localizationLocalization_apply K A⁰ L b)]
    exact hd
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b').symm
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro r ⟨c,hc,hr⟩
    choose v hv using fun i => (IsIntegralClosure.isIntegral_iff (A := B)).mp (hc i)
    let M : Matrix ι ι A := fun i j => b.repr (v (e i)) j
    have hvec : (⇑c ∘ ⇑e.symm.symm) =
        ((M.map (algebraMap A K)).map (algebraMap K L)).mulVec b' := by
      funext i
      change c (e i) = _
      rw [← hv, ← b.sum_repr (v (e i)), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change algebraMap B L (_ • _) = algebraMap K L (algebraMap A K (b.repr (v (e i)) j)) * b' j
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, Basis.localizationLocalization_apply]
    have hr' : r = M.det ^ 2 * d := by
      apply IsFractionRing.injective A K
      rw [hr, ← Algebra.discr_reindex K c e.symm, hvec, Algebra.discr_of_matrix_mulVec,
        map_mul, map_pow, h, RingHom.map_det]
      rfl
    rw [hr']
    exact Ideal.mem_span_singleton.mpr (dvd_mul_left d _)
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ?_))
    refine ⟨b'.reindex e,fun i => ?_,?_⟩
    · rw [Basis.reindex_apply, Basis.localizationLocalization_apply]
      exact (IsIntegralClosure.isIntegral_iff (A := B)).mpr ⟨_,rfl⟩
    · rw [h, Basis.coe_reindex, Algebra.discr_reindex]

end

open Polynomial
set_option maxHeartbeats 620000 in
lemma monogenic (A K B L : Type u) [CommRing A] [IsDedekindDomain A] [CommRing B]
    [IsDedekindDomain B] [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Algebra A K] [IsFractionRing A K] [Algebra A L]
    [Algebra A B] [Algebra B L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [Module.Finite A B] [Module.IsTorsionFree A B]
    (b : PowerBasis A B) :
    Ideal.discriminant A K L = Ideal.relNorm A (differentIdeal A B) := by
  letI := IsIntegralClosure.isLocalization A K L B
  let pb : PowerBasis K L := {
    gen := algebraMap B L b.gen
    dim := b.dim
    basis := b.basis.localizationLocalization K A⁰ L
    basis_eq_pow := fun i => by
      rw [Basis.localizationLocalization_apply, b.basis_eq_pow, map_pow] }
  let t := finrank K L * (finrank K L - 1) / 2
  let δ := aeval b.gen (derivative (minpoly A b.gen))
  let d := (-1 : A)^t * Algebra.intNorm A B δ
  have hd : algebraMap A K d = Algebra.discr K pb.basis := by
    rw [Algebra.discr_powerBasis_eq_norm]
    unfold d δ
    rw [map_mul, map_pow, map_neg, map_one, Algebra.algebraMap_intNorm (L := L),
      algebraMap_aeval_derivative_minpoly_eq_field (F:=K)]
  have hd' : algebraMap A K d = Algebra.discr K (fun i => algebraMap B L (b.basis i)) := by
    rw [hd]
    change Algebra.discr K (b.basis.localizationLocalization K A⁰ L) = _
    rw [show (⇑(b.basis.localizationLocalization K A⁰ L)) = (fun i => algebraMap B L (b.basis i))
      from funext (Basis.localizationLocalization_apply K A⁰ L b.basis)]
  rw [discr_span K L b.basis d hd', differentIdeal_eq_span_aeval_derivative_minpoly
    (F:=K) (E:=L) b.gen b.adjoin_gen_eq_top, Ideal.relNorm_singleton]
  exact Ideal.span_singleton_mul_left_unit ((isUnit_one (M:=A)).neg.pow t)
    (Algebra.intNorm A B δ)

set_option maxHeartbeats 620000 in
lemma discr_count [(v₀ F).HasExtension (v₀ E)]
    [IsDedekindDomain O[F]] [IsDedekindDomain O[E]] (b : PowerBasis O[F] O[E]) :
    (normalizedFactors (Ideal.discriminant O[F] F E)).count P[F] =
      finrank (ResidueField O[F]) (ResidueField O[E]) * differentExponent F E := by
  letI : Module.Finite O[F] O[E] := NumberField.LocalField.moduleFinite_canonical_integer (F:=F) (E:=E)
  letI := field_dvr F
  letI := field_dvr E
  letI := integral_torsionFree F E
  letI := isIntegralClosure_local_integer F E
  let D := differentIdeal O[F] O[E]
  have hp0 := IsDiscreteValuationRing.not_a_field O[F]
  have hq0 := IsDiscreteValuationRing.not_a_field O[E]
  have hD0 : D ≠ ⊥ := by
    have hn : (D : FractionalIdeal O[E]⁰ E) ≠ 0 := by
      rw [show D = differentIdeal O[F] O[E] from rfl, coeIdeal_differentIdeal O[F] F E O[E]]
      simp
    intro h
    exact hn (by rw [h, FractionalIdeal.coeIdeal_bot])
  obtain ⟨m,hm⟩ := nonzero_power hD0
  have hd : D = P[E] ^ differentExponent F E := by
    change D = P[E] ^ (Associates.mk P[E]).count (Associates.mk D).factors
    rw [hm, Ideal.count_associates_factors_eq (pow_ne_zero _ hq0) inferInstance hq0,
      (Ideal.prime_of_isPrime hq0 inferInstance).irreducible.normalizedFactors_pow,
      normalize_eq, Multiset.count_replicate_self]
  have hN : Ideal.relNorm O[F] P[E] =
      P[F] ^ finrank (ResidueField O[F]) (ResidueField O[E]) := by
    let G := O[E].decompositionSubgroup F
    let e : G ≃* Gal(E/F) := MulEquiv.ofBijective G.subtype
      ⟨Subtype.val_injective,fun g => ⟨lift F E g,rfl⟩⟩
    letI : IsGaloisGroup G F E := IsGaloisGroup.of_mulEquiv e (fun _ _ => rfl)
    letI : SMulDistribClass G O[E] E :=
      ⟨by intro g x y; exact (g : Gal(E/F)).map_mul (x:E) y⟩
    letI : IsGaloisGroup G O[F] O[E] := IsGaloisGroup.of_isFractionRing G O[F] O[E] F E
    letI := FractionRing.liftAlgebra O[F] (FractionRing O[E])
    letI := IsFractionRing.mulSemiringAction G O[E] (FractionRing O[E])
    letI := IsGaloisGroup.toFractionRing G O[F] O[E]
    letI := IsGaloisGroup.isGalois G (FractionRing O[F]) (FractionRing O[E])
    rw [Ideal.relNorm_eq_pow_of_isPrime_isGalois P[E] P[F], ← Ideal.inertiaDeg'_eq_inertiaDeg P[F],
      Ideal.inertiaDeg'_algebraMap]
    rfl
  unfold D at hd
  rw [monogenic O[F] F O[E] E b,hd,map_pow,hN,← pow_mul,
    (Ideal.prime_of_isPrime hp0 inferInstance).irreducible.normalizedFactors_pow,
    normalize_eq, Multiset.count_replicate_self]

end NumberField.Ramification.LocalFormula
