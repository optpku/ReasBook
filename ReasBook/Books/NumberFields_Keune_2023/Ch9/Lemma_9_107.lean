/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Lemma 9.51 · Keune, *Number Fields* -/

@[expose] public section

namespace DirichletCharacter

theorem sum_apply_int_eq_ite {N : ℕ} [NeZero N] (a : ℤ) (ha : IsCoprime a N) :
    ∑ χ : DirichletCharacter ℂ N, χ a = if a ≡ 1 [ZMOD N] then (N.totient : ℂ) else 0 := by
  have hc : (a : ZMod N) = 1 ↔ a ≡ 1 [ZMOD N] := by
    simpa using ZMod.intCast_eq_intCast_iff a 1 N
  simpa only [hc] using sum_characters_eq ℂ (a : ZMod N)

theorem sum_apply_int_eq_totient_of_modEq_one {N : ℕ} [NeZero N] {a : ℤ} (ha : IsCoprime a N)
    (h : a ≡ 1 [ZMOD N]) :
    ∑ χ : DirichletCharacter ℂ N, χ a = (N.totient : ℂ) := by
  simpa only [if_pos h] using sum_apply_int_eq_ite a ha

theorem sum_apply_int_eq_zero_of_not_modEq_one {N : ℕ} [NeZero N] {a : ℤ} (ha : IsCoprime a N)
    (h : ¬ a ≡ 1 [ZMOD N]) :
    ∑ χ : DirichletCharacter ℂ N, χ a = 0 := by
  simpa only [if_neg h] using sum_apply_int_eq_ite a ha

end DirichletCharacter

end
