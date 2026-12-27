/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Proposition_7_116_Coordinate
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Proposition 7.59 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

variable {R K L S : Type*} [CommRing R] [instIsDedekindDomain : IsDedekindDomain R]
  [instHasFiniteQuotients : Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [instIsFractionRing : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
  [instIsIntegralClosure : IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S]

-- The source's standing setup (`R` a Dedekind domain with finite residue class fields,
-- `K = Frac R`, `S` the integral closure of `R` in `L`) is part of the mathematical context of the
-- proposition even though the displayed statement only mentions `q`, `K`, `L` and `S`; `include`
-- keeps these hypotheses in the statements instead of letting Lean elide them.
include instIsDedekindDomain instHasFiniteQuotients instIsFractionRing instIsIntegralClosure

theorem exists_addSubgroup_mulEquiv_quotient_inertia_pow {q : Ideal S} [q.IsMaximal] {i : ℕ}
    (hi : 2 ≤ i)
    (hnorm : (((q ^ (i + 1)).inertia Gal(L/K)).subgroupOf ((q ^ i).inertia Gal(L/K))).Normal) :
    ∃ H : AddSubgroup (S ⧸ q),
      Nonempty ((((q ^ i).inertia Gal(L/K)) ⧸
        ((q ^ (i + 1)).inertia Gal(L/K)).subgroupOf ((q ^ i).inertia Gal(L/K))) ≃*
        Multiplicative H) := by
  classical
  obtain ⟨f, hker⟩ :
      ∃ f : (q^i).inertia Gal(L/K) →* Multiplicative (S ⧸ q),
        f.ker = ((q^(i+1)).inertia Gal(L/K)).subgroupOf ((q^i).inertia Gal(L/K)) := by
    by_cases hp : q = ⊥
    · refine ⟨1, ?_⟩
      have he : q^i = q^(i+1) := by
        rw [hp, bot_pow (by omega : i ≠ 0), bot_pow (by omega : i+1 ≠ 0)]
      simp [← he]
    · haveI : IsDomain S := (IsIntegralClosure.algebraMap_injective S R L).isDomain
      haveI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
      haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
      haveI : Ring.HasFiniteQuotients S := Ring.HasFiniteQuotients.of_module_finite R S
      letI : Finite (S ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hp
      letI : Fintype (S ⧸ q) := Fintype.ofFinite _
      let v : IsDedekindDomain.HeightOneSpectrum S := ⟨q, inferInstance, hp⟩
      obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
      exact exists_inertiaAddHom_generic q rfl π hπ _ hi
  refine ⟨f.range.toAddSubgroup', ⟨?_⟩⟩
  let e₁ := QuotientGroup.quotientMulEquivOfEq hker.symm
  let e₂ := QuotientGroup.quotientKerEquivRange f
  exact e₁.trans e₂

end Ideal
