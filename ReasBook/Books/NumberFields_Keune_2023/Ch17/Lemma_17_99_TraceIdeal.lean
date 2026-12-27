/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Inertia
public import NumberFields_Keune_2023.Ch17.Lemma_17_95

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormSteps
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]

open scoped nonZeroDivisors Pointwise
open Restriction
set_option maxRecDepth 2200

set_option maxHeartbeats 1500000 in
lemma trace_power [IsDedekindDomain O[E]] (s : ℕ) :
    traceIdeal F E s =
      P[F] ^ ((differentExponent F E + s) / Nat.card (ramificationFiltration F E 0)) := by
  let R := (ValuativeRel.valuation F).valuationSubring
  let S := (ValuativeRel.valuation E).valuationSubring
  let p := maximalIdeal R
  let q := maximalIdeal S
  let e := Nat.card (ramificationFiltration F E 0)
  let d := differentExponent F E
  let D := differentIdeal R S

  letI : Module.Finite R S := NumberField.LocalField.moduleFinite_canonical_integer (F:=F) (E:=E)
  letI := field_dvr F
  letI := field_dvr E
  letI := integral_torsionFree F E
  haveI : Module.Free R S := Module.free_of_finite_type_torsion_free'
  have integral (x : S) : IsIntegral R (x : E) :=
    (Algebra.IsIntegral.isIntegral x).algebraMap
  haveI : IsIntegralClosure S R E := by
    constructor
    · exact Subtype.val_injective
    · intro x
      constructor
      · intro hx
        exact ⟨⟨x,(Valuation.integer.integers (ValuativeRel.valuation E)).mem_of_integral
          (hx.tower_top (A := S))⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        exact integral x
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  have hq0 : q ≠ ⊥ := IsDiscreteValuationRing.not_a_field S
  haveI : p.IsPrime := inferInstanceAs ((maximalIdeal R).IsPrime)
  haveI : q.IsPrime := inferInstanceAs ((maximalIdeal S).IsPrime)
  have he0 : 0 < e := Nat.card_pos (α:=ramificationFiltration F E 0)
  have hmap : Ideal.map (algebraMap R S) p = q ^ e :=
    (map_maximal (A:=R) (B:=S)).trans (congrArg (q ^ ·) (inertia_order F E))
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ha' : p = Ideal.span {a} := ha.maximalIdeal_eq
  have hpAnti : StrictAnti (fun n : ℕ => p ^ n) :=
    strictAnti_nat_of_succ_lt fun n => Ideal.pow_succ_lt_pow hp0 n
  have hqAnti : StrictAnti (fun n : ℕ => q ^ n) :=
    strictAnti_nat_of_succ_lt fun n => Ideal.pow_succ_lt_pow hq0 n
  have hDfrac : (D : FractionalIdeal S⁰ E) ≠ 0 := by
    rw [show D = differentIdeal R S from rfl, coeIdeal_differentIdeal R F E S]
    simp
  have hD0 : D ≠ ⊥ := by
    intro hd
    apply hDfrac
    rw [hd, FractionalIdeal.coeIdeal_bot]
  obtain ⟨m,hDpow⟩ := nonzero_power hD0
  have hcount {A : Type u} [CommRing A] [IsDedekindDomain A]
      (P : Ideal A) [P.IsPrime] (hP0 : P ≠ ⊥) (k : ℕ) :
      (Associates.mk P).count (Associates.mk (P ^ k)).factors = k := by
    have hi := (Ideal.prime_of_isPrime hP0 inferInstance).irreducible
    rw [Ideal.count_associates_factors_eq (pow_ne_zero _ hP0) inferInstance hP0,
      hi.normalizedFactors_pow, normalize_eq, Multiset.count_replicate_self]
  have hd : d = m := by
    change (Associates.mk q).count (Associates.mk D).factors = m
    rw [hDpow]
    exact hcount q hq0 m
  have hDpow' : D = q ^ d := by rw [hDpow,hd]
  have traceIntegral (x : S) : IsIntegral R (Algebra.trace F E (x : E)) :=
    Algebra.isIntegral_trace (integral x)
  let traceInt (x : S) : R := ⟨Algebra.trace F E (x : E),
    (Valuation.integer.integers (ValuativeRel.valuation F)).mem_of_integral (traceIntegral x)⟩
  have hT : traceIdeal F E s = Ideal.span (traceInt '' ((q ^ s : Ideal S) : Set S)) := by
    unfold traceIdeal
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,Subtype.ext hxy⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  let T := traceIdeal F E s
  have hcontain (k : ℕ) : T ≤ p ^ k ↔ q ^ s * D ≤
      Ideal.map (algebraMap R S) (p ^ k) := by
    change traceIdeal F E s ≤ p ^ k ↔ _
    rw [hT, ha', Ideal.span_singleton_pow]
    exact DVRTrace.traceSpan_le_principal_iff (q ^ s) D traceInt (a ^ k)
      (pow_ne_zero _ ha.ne_zero) (FaithfulSMul.algebraMap_injective R S)
      (fun _ => rfl) (DVRTrace.trace_dual_membership (A := R) (B := S) (K := F) (L := E))
  exact DVRTrace.trace_ideal_from_containment p T q D e d s he0
    hmap hDpow' hpAnti hqAnti (fun h => nonzero_power h) hcontain

end NumberField.Ramification.NormSteps
