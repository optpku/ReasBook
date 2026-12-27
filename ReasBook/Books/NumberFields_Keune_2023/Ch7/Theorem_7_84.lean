/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs

/-! # Theorem 7.48 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

variable {R K L S : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S] [SMulDistribClass Gal(L/K) S L]

theorem splitsCompletely_iff_le_fixedField {p : Ideal R} [p.IsMaximal] {q : Ideal S} [q.IsMaximal]
    [q.LiesOver p] (hp : p ≠ ⊥) (hZ : (MulAction.stabilizer Gal(L/K) q).Normal)
    (K' : IntermediateField K L) :
    SplitsCompletely p K' ↔
      K' ≤ IntermediateField.fixedField (MulAction.stabilizer Gal(L/K) q) :=
  by
    rw [splitsCompletely_def, primesOver_split_iff_stabilizer_le_fixingSubgroup (S := S) hp,
      IntermediateField.le_iff_le]
    constructor
    · intro h
      exact h q ⟨inferInstance,inferInstance⟩
    · intro h P hP
      haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
      haveI : IsDomain S := (IsIntegralClosure.equiv R S L (integralClosure R L)).toMulEquiv.isDomain _
      haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
      haveI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
      haveI : IsGaloisGroup Gal(L/K) R S := IsGaloisGroup.of_isFractionRing _ _ _ K L
      haveI := hP.1
      haveI := hP.2
      obtain ⟨g,rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p q P Gal(L/K)
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      have hc : (MulAction.stabilizer Gal(L/K) q).map (MulAut.conj g).toMonoidHom =
          MulAction.stabilizer Gal(L/K) q := Subgroup.normal_iff_map_conj_eq.mp hZ g
      rw [hc]
      exact h

end Ideal
