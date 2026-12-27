/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.Unramified.Locus

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S] [SMulCommClass Gal(L/K) R S]
  [Algebra.IsInvariant R S Gal(L/K)]

noncomputable def frobenius (𝔭 : Ideal R) [𝔭.IsMaximal] [Finite (R ⧸ 𝔭)]
    (h𝔭 : Algebra.IsUnramifiedIn S 𝔭) : Gal(L/K) :=
  -- Local instance justification (proof-local temporary data): `IsIntegralClosure.finite` derives `Module.Finite R S` from the ambient AKLB setup, which is not a registered instance.
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  -- Local instance justification (proof-local temporary data): integrality of `R → S` is derived from that finiteness and serves only to produce the prime `q` below.
  letI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  -- Local instance justification (proof-local temporary data): injectivity of `R → S` is derived from `K = Frac R` and serves only to produce the prime `q` below.
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K L
  let q : Ideal.primesOver 𝔭 S := Classical.choice (Ideal.nonempty_primesOver 𝔭)
  -- Local instance justification (proof-local temporary data): the source's unramifiedness hypothesis is recorded at the chosen prime `q` inside this definition only.
  letI : Algebra.IsUnramifiedAt R q.1 := h𝔭 q.1 inferInstance inferInstance
  -- Local instance justification (proof-local temporary data): the chosen witness `q` is not a named object, so finiteness of `S ⧸ q` over `R ⧸ 𝔭` is installed only here.
  letI : Module.Finite (R ⧸ 𝔭) (S ⧸ q.1) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ 𝔭) (S ⧸ q.1)
  -- Local instance justification (proof-local temporary data): the residue field `S ⧸ q` of the chosen witness `q` is finite only inside this definition.
  letI : Finite (S ⧸ q.1) := Module.finite_of_finite (R ⧸ 𝔭)
  arithFrobAt R Gal(L/K) q.1

theorem frobenius_eq_arithFrobAt (𝔭 : Ideal R) [𝔭.IsMaximal] [Finite (R ⧸ 𝔭)]
    (h𝔭 : Algebra.IsUnramifiedIn S 𝔭) (q : Ideal S) [q.IsMaximal] [q.LiesOver 𝔭]
    [Finite (S ⧸ q)] :
    (frobenius 𝔭 h𝔭 : Gal(L/K)) = arithFrobAt R Gal(L/K) q := by
  classical
  letI : IsDomain S := Function.Injective.isDomain (algebraMap S L)
    (IsIntegralClosure.algebraMap_injective S R L)
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : Algebra.IsIntegral R S := by apply Algebra.IsIntegral.of_finite
  letI : FaithfulSMul R S := FaithfulSMul.of_field_isFractionRing R S K L
  have heq (a b : Gal(L/K)) (h : IsConj a b) : a = b := by
    obtain ⟨g, hg⟩ := h
    change (g : Gal(L/K)) * a = b * (g : Gal(L/K)) at hg
    rw [mul_comm' (g : Gal(L/K)) a] at hg
    exact mul_right_cancel hg
  let Q : Ideal.primesOver 𝔭 S := Classical.choice (Ideal.nonempty_primesOver 𝔭)
  letI : Module.Finite (R ⧸ 𝔭) (S ⧸ Q.1) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ 𝔭) (S ⧸ Q.1)
  letI : Finite (S ⧸ Q.1) := Module.finite_of_finite (R ⧸ 𝔭)
  change arithFrobAt R Gal(L/K) Q.1 = arithFrobAt R Gal(L/K) q
  exact heq _ _ (isConj_arithFrobAt R Gal(L/K) Q.1 q
    ((Ideal.over_def Q.1 𝔭).symm.trans (Ideal.over_def q 𝔭)))

end Ideal
