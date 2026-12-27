/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import NumberFields_Keune_2023.Ch9.Definition_9_62
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section

noncomputable section

namespace DirichletCharacter

namespace Primitive

noncomputable def conjGaussSum (χ : Primitive ℂ) [NeZero χ.level] : ℂ :=
  star (gaussSum χ.char ZMod.stdAddChar)

theorem conjGaussSum_def (χ : Primitive ℂ) [NeZero χ.level] :
    conjGaussSum χ = star (gaussSum χ.char ZMod.stdAddChar) :=
  rfl

theorem conjGaussSum_eq_gaussSum_inv (χ : Primitive ℂ) [NeZero χ.level] :
    conjGaussSum χ = gaussSum χ.char⁻¹ (ZMod.stdAddChar)⁻¹ := by
  change star (gaussSum χ.char ZMod.stdAddChar) = _
  exact _root_.star_gaussSum_eq _ _

/-- The conjugate-convention Gauss sum of `χ` is the Gauss sum of `χ⁻¹` against the conjugate
additive character, spelled with the multiplicative-character inverse `χ.char⁻¹`. -/
theorem conjGaussSum_eq_star_gaussSum (χ : Primitive ℂ) [NeZero χ.level] :
    conjGaussSum χ = star (gaussSum χ.char ZMod.stdAddChar) :=
  rfl

theorem conjGaussSum_ne_zero (χ : Primitive ℂ) [NeZero χ.level] :
    conjGaussSum χ ≠ 0 := by
  rcases χ with ⟨N, χ, hprim, hN⟩
  letI : NeZero N := ⟨hN⟩
  change star (gaussSum χ ZMod.stdAddChar) ≠ 0
  intro h
  have hg : gaussSum χ ZMod.stdAddChar = 0 := by
    simpa using congrArg star h
  have hz : (fun a : ZMod N => χ a) = (0 : ZMod N → ℂ) := by
    apply ZMod.dft.injective
    rw [map_zero]
    funext k
    rw [hprim.fourierTransform_eq_inv_mul_gaussSum]
    simp [hg]
  have h1 := congrFun hz (1 : ZMod N)
  simpa using h1

end Primitive

end DirichletCharacter

end
