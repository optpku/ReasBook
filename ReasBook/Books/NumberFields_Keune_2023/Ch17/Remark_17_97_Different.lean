/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

variable (F : Type u) [Field F] [ValuativeRel F]
variable (E : Type u) [Field E] [ValuativeRel E] [Algebra F E]

instance instIsTorsionFreeValuationSubring
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)] :
    Module.IsTorsionFree (ValuativeRel.valuation F).valuationSubring
      (ValuativeRel.valuation E).valuationSubring :=
  inferInstanceAs (Module.IsTorsionFree (ValuativeRel.valuation F).integer
    (ValuativeRel.valuation E).integer)

noncomputable def differentExponent
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
    [IsDedekindDomain (ValuativeRel.valuation E).valuationSubring] : ℕ :=
  (Associates.mk (IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring)).count
    (Associates.mk (differentIdeal (ValuativeRel.valuation F).valuationSubring
      (ValuativeRel.valuation E).valuationSubring)).factors

theorem differentExponent_def
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
    [IsDedekindDomain (ValuativeRel.valuation E).valuationSubring] :
    differentExponent F E =
      (Associates.mk (IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring)).count
        (Associates.mk (differentIdeal (ValuativeRel.valuation F).valuationSubring
          (ValuativeRel.valuation E).valuationSubring)).factors :=
  rfl

end Ramification

end NumberField
