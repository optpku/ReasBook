/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_74_Embeddings
public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

theorem normRelation_sum_nrRealPlaces_eq_zero {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L]
    (n : Subgroup Gal(L/K) →₀ ℤ) (hn : IsNormRelation n) :
    ∑ U ∈ n.support, n U * (Nat.card U : ℤ) *
        (InfinitePlace.nrRealPlaces (IntermediateField.fixedField U) : ℤ) = 0 :=
  ClassRelation.real_zero n hn

theorem normRelation_sum_nrComplexPlaces_eq_zero {K L : Type u} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L]
    (n : Subgroup Gal(L/K) →₀ ℤ) (hn : IsNormRelation n) :
    ∑ U ∈ n.support, n U * (Nat.card U : ℤ) *
        (InfinitePlace.nrComplexPlaces (IntermediateField.fixedField U) : ℤ) = 0 :=
  ClassRelation.complex_zero n hn

theorem normRelation_sum_nrRealPlaces_add_two_mul_nrComplexPlaces_eq_zero {K L : Type u} [Field K]
    [Field L] [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L]
    [IsGalois K L] (n : Subgroup Gal(L/K) →₀ ℤ) (hn : IsNormRelation n) :
    ∑ U ∈ n.support, n U * (Nat.card U : ℤ) *
        ((InfinitePlace.nrRealPlaces (IntermediateField.fixedField U) : ℤ) +
         2 * (InfinitePlace.nrComplexPlaces (IntermediateField.fixedField U) : ℤ)) = 0 :=
  ClassRelation.degree_zero n hn

/- Dictionary entry: the total number of infinite places of a number field is the number of real
places plus the number of complex places, so that `r_U + s_U` counts the infinite primes of `L^U`. -/

end NumberField
