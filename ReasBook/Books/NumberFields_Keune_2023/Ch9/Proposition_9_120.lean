/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.Fourier.ZMod

/-! # Proposition 9.64 · Keune, *Number Fields* -/

@[expose] public section

theorem quadraticDiscriminant_eq_sign_mul_natAbs (m : ℤ) :
    Int.sign m * (quadraticDiscriminant m).natAbs = quadraticDiscriminant m  := by
  unfold quadraticDiscriminant
  split
  · exact Int.sign_mul_natAbs _
  · rw [Int.natAbs_mul, Nat.cast_mul]
    change Int.sign m * (4 * (m.natAbs : ℤ)) = 4 * m
    rw [mul_left_comm, Int.sign_mul_natAbs]

namespace DirichletCharacter

theorem gaussSum_sq_eq_quadraticDiscriminant (m : ℤ) (hm : Squarefree m) (hm1 : m ≠ 1)
    [NeZero ((quadraticDiscriminant m).natAbs)]
    (χ : DirichletCharacter ℂ ((quadraticDiscriminant m).natAbs)) (hquad : χ.IsQuadratic)
    (hne : χ ≠ 1) (hprim : χ.IsPrimitive) (hneg : χ (-1) = (Int.sign m : ℂ)) :
    gaussSum χ ZMod.stdAddChar ^ 2 = (quadraticDiscriminant m : ℂ)  := by
  let N := (quadraticDiscriminant m).natAbs
  let τ := gaussSum χ ZMod.stdAddChar
  have hF : ZMod.dft (χ : ZMod N → ℂ) = fun a => χ (-a) * τ := by
    funext a
    simpa only [hquad.inv] using hprim.fourierTransform_eq_inv_mul_gaussSum a
  have h := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) (1 : ZMod N)
  rw [hF, ZMod.dft_mul_const, ZMod.dft_comp_neg, hF] at h
  change χ (- -(1 : ZMod N)) * τ * τ = (N : ℂ) * χ (-1) at h
  rw [neg_neg, map_one, one_mul, hneg] at h
  change τ ^ 2 = _
  rw [pow_two, h, mul_comm]
  have he := congrArg (fun z : ℤ => (z : ℂ)) (quadraticDiscriminant_eq_sign_mul_natAbs m)
  simpa only [Int.cast_mul, Int.cast_natCast] using he

end DirichletCharacter

theorem quadraticDiscriminant_natAbs_neZero {m : ℤ} (hm : Squarefree m) :
    (quadraticDiscriminant m).natAbs ≠ 0  := by
  rw [Int.natAbs_ne_zero]
  unfold quadraticDiscriminant
  split
  · exact hm.ne_zero
  · exact mul_ne_zero (by decide) hm.ne_zero
