/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.GaloisDifferentTraceCriterion
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Extension

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped NumberField WithZero

namespace NumberField.Ramification

/-- Compatible valued-field presentations of the two canonical completions
give an extension of valuations. -/
theorem adicCompletion_hasExtension_of_compatible
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    [ValuativeRel (p.adicCompletion K)] [ValuativeRel (q.adicCompletion L)]
    [(Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰).Compatible]
    [(Valued.v : Valuation (q.adicCompletion L) ℤᵐ⁰).Compatible] :
    (ValuativeRel.valuation (p.adicCompletion K)).HasExtension (ValuativeRel.valuation (q.adicCompletion L)) := by
  constructor
  apply Valuation.isEquiv_iff_val_le_one.mpr
  intro x
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  have hF := ValuativeRel.isEquiv (ValuativeRel.valuation F) (Valued.v : Valuation F ℤᵐ⁰)
  have hE := ValuativeRel.isEquiv (Valued.v : Valuation E ℤᵐ⁰) (ValuativeRel.valuation E)
  exact hF.le_one_iff_le_one.trans ((algebraMap_mem_adicCompletionIntegers_iff p q x).symm.trans hE.le_one_iff_le_one)

end NumberField.Ramification
