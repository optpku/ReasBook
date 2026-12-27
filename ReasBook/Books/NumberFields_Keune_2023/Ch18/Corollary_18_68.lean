/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_68_Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # Corollary 18.40 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [FiniteDimensional K L]

theorem dedekindZeta_ratio_eq_fixedField_mul_pow [IsGalois K L] (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hnonab : ¬ IsMulCommutative (Gal(L/K)))
    (hcard : Nat.card (Gal(L/K)) = p * q) (C D : Subgroup (Gal(L/K))) (hC : Nat.card C = p)
    (hD : Nat.card D = q) (hCnormal : C.Normal) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta L s / dedekindZeta K s =
      (dedekindZeta (IntermediateField.fixedField C) s / dedekindZeta K s) *
        (dedekindZeta (IntermediateField.fixedField D) s / dedekindZeta K s) ^ q := by
  have h := NormZeta.meta_log p q hp hq hnonab hcard C D hC hD hCnormal hs
  have ht : NormZeta.elog L s - NormZeta.elog K s =
      NormZeta.elog (IntermediateField.fixedField C) s - NormZeta.elog K s +
      (q:ℂ) * (NormZeta.elog (IntermediateField.fixedField D) s - NormZeta.elog K s) := by
    linear_combination h
  simpa only [Complex.exp_add,Complex.exp_sub,Complex.exp_nat_mul,NormZeta.elog_exp _ hs]
    using congrArg Complex.exp ht

theorem dedekindZeta_pow_eq_inv_mul_fixedField_pow [IsGalois K L] (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hnonab : ¬ IsMulCommutative (Gal(L/K)))
    (hcard : Nat.card (Gal(L/K)) = p * q) (C D : Subgroup (Gal(L/K))) (hC : Nat.card C = p)
    (hD : Nat.card D = q) (hCnormal : C.Normal) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s ^ q =
      (dedekindZeta L s)⁻¹ * dedekindZeta (IntermediateField.fixedField C) s *
        (dedekindZeta (IntermediateField.fixedField D) s) ^ q := by
  have h := NormZeta.meta_log p q hp hq hnonab hcard C D hC hD hCnormal hs
  simpa only [Complex.exp_add,Complex.exp_neg,Complex.exp_nat_mul,NormZeta.elog_exp _ hs]
    using congrArg Complex.exp h

end NumberField
