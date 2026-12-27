/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

def nthTorsionCharacters (𝔪 : Modulus K) (n : ℕ) : Subgroup (DirichletChar K 𝔪) :=
  (powMonoidHom n : DirichletChar K 𝔪 →* DirichletChar K 𝔪).ker

theorem mem_nthTorsionCharacters_iff {𝔪 : Modulus K} {n : ℕ} {χ : DirichletChar K 𝔪} :
    χ ∈ 𝔪.nthTorsionCharacters n ↔ χ ^ n = 1 := Iff.rfl

theorem le_nthTorsionCharacters_iff {𝔪 : Modulus K} {n : ℕ}
    {H : Subgroup (DirichletChar K 𝔪)} :
    H ≤ 𝔪.nthTorsionCharacters n ↔ ∀ χ ∈ H, χ ^ n = 1 :=
  ⟨fun h χ hχ => h hχ, fun h χ hχ => h χ hχ⟩

end Modulus

end NumberField
