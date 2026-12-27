/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.KummerDedekind
public import Mathlib.RingTheory.Conductor
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Lemma 7.10 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v w x

open Ideal Polynomial

namespace KummerDedekind

section

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
  [CommRing R] [instIsDomain : IsDomain R] [instIsDVR : IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [instIsFractionRing : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [instIsScalarTowerRK : IsScalarTower R K L]
  [instFiniteDimensional : FiniteDimensional K L] [instIsSeparable : Algebra.IsSeparable K L]
  [CommRing S] [instIsDedekindDomainS : IsDedekindDomain S]
  [Algebra R S] [instIsTorsionFree : Module.IsTorsionFree R S] [Algebra S L]
  [instIsScalarTowerRS : IsScalarTower R S L]
  [instIsIntegralClosure : IsIntegralClosure S R L]

-- The standing setup of §7: `R` is a discrete valuation ring with `K = Frac R`, `L / K` is a
-- finite separable extension, and `S` is the integral closure of `R` in `L`. Most of these
-- hypotheses do not occur in the types of the statements below, so `include` keeps the whole setup
-- in the statement, which is this chapter's convention for the standing hypotheses; without it
-- Lean would silently drop them and the statement would no longer be faithful to the source.
include instIsDomain instIsDVR instIsFractionRing instIsScalarTowerRK instFiniteDimensional
  instIsSeparable instIsDedekindDomainS instIsScalarTowerRS instIsIntegralClosure

theorem span_aeval_isMaximal_and_liesOver_of_dvr_powerBasis (x : S)
    (hgenS : Algebra.adjoin R ({x} : Set S) = ⊤)
    (hgenK : Algebra.adjoin K ({algebraMap S L x} : Set L) = ⊤)
    (I : Ideal R) (hI : I.IsMaximal) (hI' : I ≠ ⊥) (g : R[X]) (hgMonic : g.Monic)
    (hgIrr : Irreducible (g.map (Ideal.Quotient.mk I)))
    (hgDvd : g.map (Ideal.Quotient.mk I) ∣ (minpoly R x).map (Ideal.Quotient.mk I)) :
    (Ideal.span (I.map (algebraMap R S) ∪ {g.aeval x})).IsMaximal ∧
      (Ideal.span (I.map (algebraMap R S) ∪ {g.aeval x})).LiesOver I := by
  classical
  letI : I.IsMaximal := hI
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  let P : Ideal S := Ideal.span ((I.map (algebraMap R S) : Set S) ∪ {Polynomial.aeval x g})
  change P.IsMaximal ∧ P.LiesOver I
  have hx : IsIntegral R x := IsIntegralClosure.isIntegral R L x
  have hm : ((minpoly R x).map (Ideal.Quotient.mk I)).Monic := (minpoly.monic hx).map _
  have hgmem : g.map (Ideal.Quotient.mk I) ∈
      UniqueFactorizationMonoid.normalizedFactors ((minpoly R x).map (Ideal.Quotient.mk I)) :=
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hm.ne_zero).mpr
      ⟨hgIrr, (hgMonic.map _).normalize_eq_self, hgDvd⟩
  have hc : (conductor R x).comap (algebraMap R S) ⊔ I = ⊤ := by
    simp [conductor_eq_top_of_adjoin_eq_top hgenS]
  have hPmem : P ∈ UniqueFactorizationMonoid.normalizedFactors (I.map (algebraMap R S)) := by
    have he := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
      (x := x) (Q := g) hI hgmem hI' hc hx
    dsimp only [P]
    rw [← he]
    exact Subtype.property _
  have hPir : Irreducible P :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hPmem
  have hPmax : P.IsMaximal :=
    (Ideal.isPrime_of_prime hPir.prime).isMaximal hPir.ne_zero
  refine ⟨hPmax, ?_⟩
  have hmap : I.map (algebraMap R S) ≤ P := by
    intro y hy
    exact Ideal.subset_span (Or.inl hy)
  have hle : I ≤ P.comap (algebraMap R S) := Ideal.map_le_iff_le_comap.mp hmap
  have hne : P.comap (algebraMap R S) ≠ ⊤ := by
    intro h
    have hone : (1 : R) ∈ P.comap (algebraMap R S) := by simp [h]
    change (algebraMap R S) 1 ∈ P at hone
    rw [map_one] at hone
    exact hPmax.ne_top ((Ideal.eq_top_iff_one P).2 hone)
  exact ⟨hI.eq_of_le hne hle⟩

end

end KummerDedekind
