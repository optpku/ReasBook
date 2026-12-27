/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Remark_17_97_Different
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

variable (F : Type u) [Field F] [ValuativeRel F]
variable (E : Type u) [Field E] [ValuativeRel E] [Algebra F E]

noncomputable def traceIdeal (s : ℕ) : Ideal (ValuativeRel.valuation F).valuationSubring :=
  Ideal.span {y : (ValuativeRel.valuation F).valuationSubring |
    ∃ x ∈ (IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring) ^ s,
      Algebra.trace F E (x : E) = (y : F)}

theorem traceIdeal_def (s : ℕ) :
    traceIdeal F E s =
      Ideal.span {y : (ValuativeRel.valuation F).valuationSubring |
        ∃ x ∈ (IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring) ^ s,
          Algebra.trace F E (x : E) = (y : F)} :=
  rfl

theorem mem_traceIdeal_iff {s : ℕ} {y : (ValuativeRel.valuation F).valuationSubring} :
    y ∈ traceIdeal F E s ↔
      y ∈ Ideal.span {y : (ValuativeRel.valuation F).valuationSubring |
        ∃ x ∈ (IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring) ^ s,
          Algebra.trace F E (x : E) = (y : F)} :=
  Iff.rfl

noncomputable def traceValuation (s : ℕ)
    [IsDedekindDomain (ValuativeRel.valuation F).valuationSubring]
    [IsDedekindDomain (ValuativeRel.valuation E).valuationSubring] : ℕ :=
  (Associates.mk (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).valuationSubring)).count
    (Associates.mk (traceIdeal F E s)).factors

theorem traceValuation_def (s : ℕ)
    [IsDedekindDomain (ValuativeRel.valuation F).valuationSubring]
    [IsDedekindDomain (ValuativeRel.valuation E).valuationSubring] :
    traceValuation F E s =
      (Associates.mk (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).valuationSubring)).count
        (Associates.mk (traceIdeal F E s)).factors :=
  rfl

end Ramification

end NumberField
