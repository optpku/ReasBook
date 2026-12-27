/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_58
public import NumberFields_Keune_2023.Ch15.Exercise_15_134_Kummer

/-! # Proposition 15.37 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

namespace NumberField

universe u

/-- The complete splitting criterion in the Kummer case. -/
theorem splitsCompletely_of_kummer_of_dirichletCharKernel_trivialAtPrime
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {n : ℕ} (hL : IsKummerExtension n K L) (m : Modulus K) (hm : m.IsRepresentableModulo L) (p : Ideal (𝓞 K)) [p.IsMaximal]
    (h : ∀ χ ∈ Modulus.DirichletChar.conormKernel m L,
      (Modulus.primitiveCharacter χ).IsTrivialAtPrime p) :
    Ideal.SplitsCompletely p (⊤ : IntermediateField K L) := by
  -- The general proof uses the cyclic Kummer argument in NFSplit.cyclic_finite
  -- directly, so this specialization does not enter the proof of Theorem 15.39.
  letI := hL.isAbelianGalois
  exact splitsCompletely_of_dirichletCharKernel_trivialAtPrime m hm p h

end NumberField
