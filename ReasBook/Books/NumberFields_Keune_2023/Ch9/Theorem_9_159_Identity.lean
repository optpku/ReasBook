/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Fourier
public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Weighted

@[expose] public noncomputable section
namespace NFQuarter
open HurwitzZeta Complex ZMod Finset NumberField DirichletCharacter
open scoped Real
variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 1500000 in
lemma finite_L (χ : DirichletCharacter ℂ N) (ho : χ (-1) = -1)
    (h0 : χ 0 = 0) (hne : χ ≠ 1) (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) :
    -gaussSum χ stdAddChar * DirichletCharacter.LFunction χ 1 =
    ((π:ℂ)*I/N) * ∑ k ∈ range N, χ k * (k:ℂ) := by
  rw [← fourier_value χ ho h0 hne,← ZMod.LFunction_dft (χ : ZMod N → ℂ) (Or.inl h0)]
  rw [DirichletCharacter.LFunction,ZMod.LFunction,ZMod.LFunction,mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hp.fourierTransform_eq_inv_mul_gaussSum,hq.inv,← neg_one_mul j,map_mul,ho]
  ring

set_option maxHeartbeats 1500000 in
lemma combine (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 ≠ 1) (hm : m < -1)
    (hn : N = (4 * m).natAbs) (χ : DirichletCharacter ℂ N)
    (ho : χ (-1) = -1) (hne : χ ≠ 1) (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (hg : NFSign.Good χ) (ht : gaussSum χ stdAddChar = Real.sqrt N * I) :
    (classNumber K : ℂ) = ∑ n ∈ Icc 1 (-m).toNat, χ n := by
  have he : N = 4*(-m).toNat := by omega
  have h0 : χ 0 = 0 := by simpa using even_zero χ he 0
  have hz := finite_L χ ho h0 hne hp hq
  rw [ht,← class_L m hn hm χ hg ho x hx h,reduced χ he hp ho (by omega)] at hz
  have hn' : (N:ℂ) = 4*((-m).toNat:ℂ) := by exact_mod_cast he
  rw [← hn'] at hz
  have hp' : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hr : (Real.sqrt N:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hi := I_ne_zero
  have hnz : (N:ℂ) ≠ 0 := NeZero.ne _
  field_simp at hz
  exact neg_injective hz
end NFQuarter
