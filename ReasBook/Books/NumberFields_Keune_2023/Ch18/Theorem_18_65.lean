/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Theorem_18_65_Euler
public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # Theorem 18.38 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

theorem normRelation_prod_dedekindZeta_zpow_eq_one {K L : Type u} [Field K] [Field L]
    [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L]
    (n : Subgroup Gal(L/K) →₀ ℤ) (hn : IsNormRelation n) {s : ℂ} (hs : 1 < s.re) :
    ∏ U ∈ n.support,
        (dedekindZeta (IntermediateField.fixedField U) s) ^ (n U * (Nat.card U : ℤ)) = 1 :=
  NormZeta.relation n hn hs

end NumberField
