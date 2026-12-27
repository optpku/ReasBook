/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Definition_17_60_TracePairing
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant

@[expose] public section

noncomputable section

namespace NumberField.Different

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
variable [Algebra.IsSeparable K L]
variable [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
variable [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
variable [Module.Finite R S] [Module.IsTorsionFree R S]

theorem discriminant_eq_relNorm_differentIdeal :
    Ideal.discriminant R K L = Ideal.relNorm R (differentIdeal R S) :=
  le_antisymm (discr_le_norm R K L S) (norm_le_discr R K L S)

theorem relNorm_differentIdeal :
    Ideal.relNorm R (differentIdeal R S) = Ideal.discriminant R K L :=
  discriminant_eq_relNorm_differentIdeal.symm

end NumberField.Different
