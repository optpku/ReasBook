/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

open scoped NumberField

noncomputable section

open IsDedekindDomain

universe u uE

namespace NumberField

def localConductor {K : Type u} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (E : Type uE) [Field E] [Algebra (v.adicCompletion K) E] : Ideal (𝓞 K) :=
  v.asIdeal ^ (v.adicCompletionIntegers K).conductorLevel E

end NumberField
