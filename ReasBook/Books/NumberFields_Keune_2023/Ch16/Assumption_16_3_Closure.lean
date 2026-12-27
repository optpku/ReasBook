/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Assumption_16_2_PadicEmbedding
public import Mathlib.FieldTheory.IntermediateField.Basic

@[expose] public section

noncomputable section

open IsDedekindDomain
open scoped NumberField

universe u

namespace NumberField

/-- A designated prime above `p` and its compatible embedding into the p-adic algebraic closure. -/
structure FixedPadicClosure (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] where
  /-- The designated prime of the number field. -/
  prime : HeightOneSpectrum (𝓞 K)
  /-- The designated prime lies above the rational prime `p`. -/
  liesOver : prime.asIdeal.LiesOver (Ideal.span {(p : ℤ)})
  /-- The completion embeds over `ℚ_[p]`. -/
  completion : letI := liesOver; PadicEmbedding K p prime

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The embedding of the number field is over the rational field. -/
def FixedPadicClosure.numberFieldEmbedding (d : FixedPadicClosure K p) : K →ₐ[ℚ] PadicAlgCl p :=
  letI := d.liesOver
  letI := d.completion.algebra
  letI := d.completion.scalarTower
  (d.completion.embedding.restrictScalars ℚ).comp (IsScalarTower.toAlgHom ℚ K _)

/-- Image of the designated completion in the fixed closure. -/
def FixedPadicClosure.completionImage (d : FixedPadicClosure K p) :
    IntermediateField ℚ_[p] (PadicAlgCl p) :=
  letI := d.liesOver
  letI := d.completion.algebra
  d.completion.embedding.fieldRange

end NumberField
