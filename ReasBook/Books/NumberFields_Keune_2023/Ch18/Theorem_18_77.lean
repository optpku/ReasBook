/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Theorem_18_77_Tower
public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Basic

/-! # Theorem 18.45 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

universe u

namespace NumberField

open Classical in

theorem normRelation_prod_discriminant_zpow_eq_one {K L : Type u} [Field K] [Field L]
    [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L]
    (n : Subgroup Gal(L/K) →₀ ℤ) (hn : IsNormRelation n) :
    ∏ U ∈ n.support,
        ((Ideal.discriminant (𝓞 K) K (IntermediateField.fixedField U) :
            FractionalIdeal (𝓞 K)⁰ K) ^ (n U * (Nat.card U : ℤ))) = 1 :=
  Different.discr_identity n hn

open Classical in

theorem normRelation_sum_count_discriminant_eq_zero {K L : Type u} [Field K] [Field L]
    [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L]
    (n : Subgroup Gal(L/K) →₀ ℤ) (hn : IsNormRelation n) (v : HeightOneSpectrum (𝓞 K)) :
    ∑ U ∈ n.support, n U * (Nat.card U : ℤ) *
        FractionalIdeal.count K v
          (Ideal.discriminant (𝓞 K) K (IntermediateField.fixedField U) :
            FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  classical
  have h := congrArg (FractionalIdeal.count K v) (normRelation_prod_discriminant_zpow_eq_one n hn)
  rw [FractionalIdeal.count_one,FractionalIdeal.count_prod] at h
  · simpa only [FractionalIdeal.count_zpow] using h
  · intro H _
    exact zpow_ne_zero _ (Different.discr_nonzero (K:=K) (IntermediateField.fixedField H))

end NumberField
