/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_97_IdealGroup
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.Unramified.Locus

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

noncomputable def generalizedFrobenius (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Abelianization Gal(L/K) :=
  -- Local instance justification (proof-local temporary data): `𝓞 L` is finite over `𝓞 K`.
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  -- Local instance justification (proof-local temporary data): `𝓞 K → 𝓞 L` is injective.
  letI : FaithfulSMul (𝓞 K) (𝓞 L) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  let Q : Ideal.primesOver 𝔭.asIdeal (𝓞 L) :=
    Classical.choice (Ideal.nonempty_primesOver 𝔭.asIdeal)
  -- Local instance justification (proof-local temporary data): residue field of `Q` is finite.
  letI : Module.Finite ((𝓞 K) ⧸ 𝔭.asIdeal) ((𝓞 L) ⧸ Q.1) :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) ((𝓞 K) ⧸ 𝔭.asIdeal) ((𝓞 L) ⧸ Q.1)
  -- Local instance justification (proof-local temporary data): residue field of `𝔭` is finite.
  letI : Finite ((𝓞 K) ⧸ 𝔭.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  -- Local instance justification (proof-local temporary data): residue field of `Q` is finite.
  letI : Finite ((𝓞 L) ⧸ Q.1) := Module.finite_of_finite ((𝓞 K) ⧸ 𝔭.asIdeal)
  Abelianization.of (arithFrobAt (𝓞 K) Gal(L/K) Q.1)

theorem generalizedFrobenius_eq_arithFrobAt (𝔭 : HeightOneSpectrum (𝓞 K))
    (Q : Ideal.primesOver 𝔭.asIdeal (𝓞 L)) [Finite ((𝓞 L) ⧸ Q.1)] :
    generalizedFrobenius K L 𝔭 = Abelianization.of (arithFrobAt (𝓞 K) Gal(L/K) Q.1) := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  let Q₀ : Ideal.primesOver 𝔭.asIdeal (𝓞 L) := Classical.choice (Ideal.nonempty_primesOver 𝔭.asIdeal)
  letI : Finite ((𝓞 L) ⧸ Q₀.1) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q₀.1)
  change Abelianization.of (arithFrobAt (𝓞 K) Gal(L/K) Q₀.1) = _
  have hc := isConj_arithFrobAt (𝓞 K) Gal(L/K) Q₀.1 Q.1
    (Q₀.2.2.over.symm.trans Q.2.2.over)
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  rw [← hg]
  simp [map_mul]

noncomputable def commutatorFixedFieldFrobenius (𝔭 : HeightOneSpectrum (𝓞 K)) :
    Gal(IntermediateField.fixedField (commutator Gal(L/K))/K) :=
  let M : IntermediateField K L := IntermediateField.fixedField (commutator Gal(L/K))
  -- Local instance justification (proof-local temporary data): `𝓞 M` is finite over `𝓞 K`.
  letI : Module.Finite (𝓞 K) (𝓞 M) := IsIntegralClosure.finite (𝓞 K) K M (𝓞 M)
  -- Local instance justification (proof-local temporary data): `𝓞 M` is integral over `𝓞 K`.
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 M) := Algebra.IsIntegral.of_finite (𝓞 K) (𝓞 M)
  -- Local instance justification (proof-local temporary data): `𝓞 K → 𝓞 M` is injective.
  letI : FaithfulSMul (𝓞 K) (𝓞 M) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 M) K M
  let Q : Ideal.primesOver 𝔭.asIdeal (𝓞 M) :=
    Classical.choice (Ideal.nonempty_primesOver 𝔭.asIdeal)
  -- Local instance justification (proof-local temporary data): residue field of `Q` is finite.
  letI : Module.Finite ((𝓞 K) ⧸ 𝔭.asIdeal) ((𝓞 M) ⧸ Q.1) :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) ((𝓞 K) ⧸ 𝔭.asIdeal) ((𝓞 M) ⧸ Q.1)
  -- Local instance justification (proof-local temporary data): residue field of `𝔭` is finite.
  letI : Finite ((𝓞 K) ⧸ 𝔭.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  -- Local instance justification (proof-local temporary data): residue field of `Q` is finite.
  letI : Finite ((𝓞 M) ⧸ Q.1) := Module.finite_of_finite ((𝓞 K) ⧸ 𝔭.asIdeal)
  arithFrobAt (𝓞 K) Gal(M/K) Q.1

end NumberField
