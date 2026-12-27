/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_95_TraceIdeal
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

variable (F : Type u) [Field F]
variable (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
variable [IsGalois F E] [Finite Gal(E/F)] [DecidableEq Gal(E/F)]

noncomputable def normExpansionContribution (I : Finset Gal(E/F)) (γ : E) : E :=
  ∑ τ ∈ I, (τ : E →+* E) γ

noncomputable def conjugateSubsetProduct (I : Finset Gal(E/F)) (γ : E) : E :=
  ∏ τ ∈ I, (τ : E →+* E) γ

theorem normExpansionContribution_def (I : Finset Gal(E/F)) (γ : E) :
    normExpansionContribution F E I γ = ∑ τ ∈ I, (τ : E →+* E) γ :=
  rfl

noncomputable def normExpansion (γ : E) : Finset Gal(E/F) → E :=
  fun I => normExpansionContribution F E I γ

theorem normExpansion_def (γ : E) :
    normExpansion F E γ = fun I => normExpansionContribution F E I γ :=
  rfl

end Ramification

end NumberField
