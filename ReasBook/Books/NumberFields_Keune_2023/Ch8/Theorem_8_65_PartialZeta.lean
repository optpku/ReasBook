/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Notation_8_18
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

noncomputable section

universe u

open scoped NumberField Real

namespace NumberField

open InfinitePlace Units

noncomputable def partialZeta (K : Type u) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) : ℂ → ℂ :=
  LSeries (fun n ↦ (NumberField.Ideal.countOfNormInClass K C n : ℂ))

/-- Unfolding companion for `NumberField.partialZeta`: the partial zeta function of an ideal class
`C` is the `LSeries` of the class-wise ideal counting function `countOfNormInClass K C`. -/
theorem partialZeta_def (K : Type u) [Field K] [NumberField K] (C : ClassGroup (𝓞 K)) (s : ℂ) :
    partialZeta K C s = LSeries (fun n ↦ (NumberField.Ideal.countOfNormInClass K C n : ℂ)) s :=
  rfl

noncomputable def partialZetaResidue (K : Type u) [Field K] [NumberField K] : ℝ :=
  (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
    (torsionOrder K * Real.sqrt |discr K|)

/-- Unfolding companion for `NumberField.partialZetaResidue`, mirroring
`NumberField.dedekindZeta_residue_def`: the residue `κ` is the closed form
`2^r · (2π)^s · Reg(K) / (w(K) · √|disc(K)|)`. -/
theorem partialZetaResidue_def (K : Type u) [Field K] [NumberField K] :
    partialZetaResidue K =
      (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
        (torsionOrder K * Real.sqrt |discr K|) :=
  rfl

end NumberField
