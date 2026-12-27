/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Assumption_16_3_Closure

@[expose] public section

open scoped NumberField

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The rational embedding of the number field into the fixed p-adic algebraic closure. -/
theorem numberField_isSubfield (d : FixedPadicClosure K p) :
    Function.Injective d.numberFieldEmbedding :=
  d.numberFieldEmbedding.injective

/-- The designated prime lies over the rational prime. -/
theorem numberField_designatedPrime_liesOver_p (d : FixedPadicClosure K p) :
    d.prime.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
  d.liesOver

/-- The designated completion embeds as an extension of `ℚ_[p]`. -/
theorem numberField_completion_isSubfield (d : FixedPadicClosure K p) :
    letI := d.liesOver
    letI := d.completion.algebra
    Nonempty (d.prime.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p) :=
  letI := d.liesOver
  letI := d.completion.algebra
  ⟨d.completion.embedding⟩

end NumberField
