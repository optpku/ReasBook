/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53
public import NumberFields_Keune_2023.Ch13.Proposition_13_70_Conorm

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def IsRepresentableModulo (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (𝔪 : Modulus K) : Prop :=
  ∀ (𝔫 : Modulus K) (χ : DirichletChar K 𝔫),
    χ ∈ DirichletChar.conormKernel 𝔫 L → conductor χ ∣ 𝔪

def IsExtensionConductor (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (𝔪₀ : Modulus K) : Prop :=
  IsRepresentableModulo L 𝔪₀ ∧ ∀ 𝔫 : Modulus K, IsRepresentableModulo L 𝔫 → 𝔪₀ ∣ 𝔫

end Modulus

end NumberField
