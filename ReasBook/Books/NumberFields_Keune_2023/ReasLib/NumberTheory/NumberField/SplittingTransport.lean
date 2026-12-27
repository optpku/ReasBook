/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.SplittingFibers
public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.FieldTheory.Galois.GaloisClosure

@[expose] public noncomputable section
open Ideal Module
open scoped NumberField

namespace NumberField

private def primesOverComapEquivAux
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    (e : S ≃ₐ[R] T) (p : Ideal R)
    (Q : ↥(p.primesOver T)) : ↥(p.primesOver S) := by
  letI : Q.val.IsPrime := Q.property.1
  letI : Q.val.LiesOver p := Q.property.2
  refine ⟨Ideal.comap e Q.val, ?_, ?_⟩
  · exact Ideal.comap_isPrime (f := e) (K := Q.val)
  · exact Ideal.LiesOver.of_eq_comap
      (P := Ideal.comap e Q.val) (p := p) (Q := Q.val) e rfl

set_option maxHeartbeats 2000000 in
lemma ncard_over_equiv
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    (e : S ≃ₐ[R] T) (p : Ideal R) :
    (p.primesOver S).ncard = (p.primesOver T).ncard := by
  let u : ↥(p.primesOver S) ≃ ↥(p.primesOver T) :=
    { toFun := primesOverComapEquivAux e.symm p
      invFun := primesOverComapEquivAux e p
      left_inv := by
        intro P
        apply Subtype.ext
        ext x
        change e.symm (e x) ∈ P.val ↔ x ∈ P.val
        rw [e.symm_apply_apply]
      right_inv := by
        intro Q
        apply Subtype.ext
        ext x
        change e (e.symm x) ∈ Q.val ↔ x ∈ Q.val
        rw [e.apply_symm_apply] }
  exact Nat.card_congr u

private def canonicalSplit (K L : Type*) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (p : Ideal (𝓞 K)) : Prop :=
  ∀ q ∈ p.primesOver (integralClosure (𝓞 K) L),
    q.ramificationIdx (𝓞 K) = 1 ∧ q.inertiaDeg (𝓞 K) = 1

@[implicit_reducible]
private def canonicalAlg (K L : Type*) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] : Algebra (𝓞 K) L := inferInstance

private lemma canonicalAlg_map (K L : Type*) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] :
    @algebraMap (𝓞 K) L _ _ (canonicalAlg K L) =
      (algebraMap K L).comp (algebraMap (𝓞 K) K) :=
  IsScalarTower.algebraMap_eq (𝓞 K) K L

set_option maxHeartbeats 2000000 in
private lemma split_algebra (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L]
    (p : Ideal (𝓞 K)) (a : Algebra (𝓞 K) L)
    (ha : letI := a; IsScalarTower (𝓞 K) K L) :
    (letI := a; ∀ q ∈ p.primesOver (integralClosure (𝓞 K) L),
      q.ramificationIdx (𝓞 K) = 1 ∧ q.inertiaDeg (𝓞 K) = 1) ↔
    canonicalSplit K L p := by
  have hcanonical := canonicalAlg_map K L
  have h : a = canonicalAlg K L := by
    letI : Algebra (𝓞 K) L := a
    letI : IsScalarTower (𝓞 K) K L := ha
    apply Algebra.algebra_ext
    intro x
    exact DFunLike.congr_fun
      ((IsScalarTower.algebraMap_eq (𝓞 K) K L).trans hcanonical.symm) x
  rw [h]
  rfl

set_option maxHeartbeats 2000000 in
private lemma split_canonical (K F : Type*) [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] [IsGalois K F]
    (p : Ideal (𝓞 K)) [p.IsMaximal] :
    (∀ q ∈ p.primesOver (integralClosure (𝓞 K) F),
      q.ramificationIdx (𝓞 K) = 1 ∧ q.inertiaDeg (𝓞 K) = 1) ↔
      (p.primesOver (𝓞 F)).ncard = finrank K F := by
  haveI : IsDedekindDomain (integralClosure (𝓞 K) F) :=
    integralClosure.isDedekindDomain (𝓞 K) K F
  haveI : IsFractionRing (integralClosure (𝓞 K) F) F :=
    IsIntegralClosure.isFractionRing_of_finite_extension (𝓞 K) K F _
  haveI : Module.Finite (𝓞 K) (integralClosure (𝓞 K) F) :=
    IsIntegralClosure.finite (𝓞 K) K F _
  let e : integralClosure (𝓞 K) F ≃ₐ[𝓞 K] (𝓞 F) :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) F) F (𝓞 F)
  exact (split_card_iff K F (integralClosure (𝓞 K) F) p).trans
    (by rw [ncard_over_equiv e p])

set_option maxHeartbeats 2000000 in
private lemma canonical_equiv (K F G : Type*) [Field K] [Field F] [Field G]
    [NumberField K] [NumberField F] [NumberField G] [Algebra K F] [Algebra K G]
    (e : F ≃ₐ[K] G) (p : Ideal (𝓞 K)) :
    (p.primesOver (𝓞 F)).ncard = (p.primesOver (𝓞 G)).ncard := by
  let e' : integralClosure (𝓞 K) F ≃ₐ[𝓞 K] integralClosure (𝓞 K) G :=
    (e.restrictScalars (𝓞 K)).mapIntegralClosure
  exact ncard_over_equiv
    (((IsIntegralClosure.equiv (𝓞 K) (𝓞 F) F (integralClosure (𝓞 K) F)).trans e').trans
      (IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) G) G (𝓞 G))) p

lemma split_full_iff
    (K E : Type*) [Field K] [Field E]
    [NumberField K] [NumberField E]
    [Algebra K E] [Algebra (𝓞 K) E]
    [IsScalarTower (𝓞 K) K E]
    (F : IntermediateField K E) [IsGalois K F]
    (p : Ideal (𝓞 K)) [p.IsMaximal] :
    Ideal.SplitsCompletely p F ↔
      (p.primesOver (𝓞 F)).ncard = finrank K F := by
  exact (split_algebra K F p (IntermediateField.algebra' F) (IntermediateField.isScalarTower F)).trans
    (split_canonical K F p)

set_option maxHeartbeats 2000000 in
lemma split_equiv
    (K E D : Type*) [Field K] [Field E] [Field D]
    [NumberField K] [NumberField E] [NumberField D]
    [Algebra K E] [Algebra K D]
    [Algebra (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    [Algebra (𝓞 K) D] [IsScalarTower (𝓞 K) K D]
    (F : IntermediateField K E) (G : IntermediateField K D)
    [IsGalois K F] [IsGalois K G]
    (e : F ≃ₐ[K] G)
    (p : Ideal (𝓞 K)) [p.IsMaximal] :
    Ideal.SplitsCompletely p F ↔ Ideal.SplitsCompletely p G := by
  rw [split_full_iff K E F p, split_full_iff K D G p,
    canonical_equiv K F G e p, e.toLinearEquiv.finrank_eq]
end NumberField
