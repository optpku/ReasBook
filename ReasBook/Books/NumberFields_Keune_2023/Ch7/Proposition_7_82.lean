/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Proposition_7_82_GroupIsomorphism

/-! # Proposition 7.46 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

universe u v w x y

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S]

noncomputable def stabilizerOnQuotient_spec (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    MulAction.stabilizer Gal(L/K) q ⧸
        (N ⊓ MulAction.stabilizer Gal(L/K) q).subgroupOf (MulAction.stabilizer Gal(L/K) q) ≃*
      MulAction.stabilizer Gal(IntermediateField.fixedField N/K) (q.under S') :=
  Ideal.stabilizerOnQuotient q N S' h_canon h_canon' h_restrict

noncomputable def inertiaOnQuotient_spec (q : Ideal S) [q.IsMaximal] (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s) :
    q.inertia Gal(L/K) ⧸ (N ⊓ q.inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K)) ≃*
      (q.under S').inertia Gal(IntermediateField.fixedField N/K) :=
  Ideal.inertiaOnQuotient q N S' h_canon h_canon' h_restrict

/-- Representative formula for the decomposition-group clause: on the class of `σ ∈ Z_K(q)`, the
induced isomorphism `Z_K(q)/(N ∩ Z_K(q)) ≃* Z_K(q^N)` sends `σN` to `σ|L^N`, i.e. to
`Ideal.stabilizerRestriction σ`. -/
theorem stabilizerOnQuotient_apply_spec (q : Ideal S) [q.IsMaximal]
    (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s)
    (σ : MulAction.stabilizer Gal(L/K) q) :
    stabilizerOnQuotient_spec q N S' h_canon h_canon' h_restrict (QuotientGroup.mk σ) =
      stabilizerRestriction q N S' h_canon h_canon' h_restrict σ := by
  exact Ideal.stabilizerOnQuotient_apply q N S' h_canon h_canon' h_restrict σ

/-- Representative formula for the inertia-group clause: on the class of `σ ∈ T_K(q)`, the induced
isomorphism `T_K(q)/(N ∩ T_K(q)) ≃* T_K(q^N)` sends `σN` to `σ|L^N`, i.e. to
`Ideal.inertiaRestriction σ`. -/
theorem inertiaOnQuotient_apply_spec (q : Ideal S) [q.IsMaximal]
    (N : Subgroup Gal(L/K)) [N.Normal]
    (S' : Type y) [CommRing S'] [Algebra R S'] [Algebra S' (IntermediateField.fixedField N)]
    [IsScalarTower R S' (IntermediateField.fixedField N)]
    [IsIntegralClosure S' R (IntermediateField.fixedField N)] [Algebra S' S]
    [IsScalarTower R S' S] [MulSemiringAction Gal(IntermediateField.fixedField N/K) S']
    [IsGalois K (IntermediateField.fixedField N)]
    (h_canon : ∀ (σ : Gal(L/K)) (x : S), σ • x = galRestrict R K L S σ x)
    (h_canon' : ∀ (τ : Gal(IntermediateField.fixedField N/K)) (x : S'),
      τ • x = galRestrict R K (IntermediateField.fixedField N) S' τ x)
    (h_restrict : ∀ (σ : Gal(L/K)) (s : S'),
      algebraMap S' S ((AlgEquiv.restrictNormalHom (IntermediateField.fixedField N) σ) • s) =
        σ • algebraMap S' S s)
    (σ : q.inertia Gal(L/K)) :
    inertiaOnQuotient_spec q N S' h_canon h_canon' h_restrict (QuotientGroup.mk σ) =
      inertiaRestriction q N S' h_canon h_canon' h_restrict σ := by
  exact Ideal.inertiaOnQuotient_apply q N S' h_canon h_canon' h_restrict σ

end Ideal
