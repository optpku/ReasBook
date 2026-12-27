/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables

@[expose] public section

noncomputable section

open MvPolynomial

namespace Continuant

universe u

variable {R : Type u} [CommSemiring R]

def p : ℕ → MvPolynomial ℕ R
  | 0 => 0
  | 1 => 1
  | n + 2 => X n * p (n + 1) + p n

def q : ℕ → MvPolynomial ℕ R
  | 0 => 1
  | 1 => 0
  | n + 2 => X n * q (n + 1) + q n

lemma p_zero : p 0 = (0 : MvPolynomial ℕ R) := rfl

lemma p_one : p 1 = (1 : MvPolynomial ℕ R) := rfl

lemma p_add_two (n : ℕ) : p (n + 2) = (X n : MvPolynomial ℕ R) * p (n + 1) + p n := rfl

lemma q_zero : q 0 = (1 : MvPolynomial ℕ R) := rfl

lemma q_one : q 1 = (0 : MvPolynomial ℕ R) := rfl

lemma q_add_two (n : ℕ) : q (n + 2) = (X n : MvPolynomial ℕ R) * q (n + 1) + q n := rfl

end Continuant

end
