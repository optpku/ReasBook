/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Proposition 4.11 · Keune, *Number Fields* -/

@[expose] public section

namespace legendreSym

private theorem jacobi_mod_four_one {m : ℤ} (hm : m % 4 = 1) {p : ℕ} (hp : Odd p) :
    jacobiSym m p = jacobiSym (p : ℤ) m.natAbs := by
  rcases Int.natAbs_eq m with hmpos | hmneg
  · have hmod : m.natAbs % 4 = 1 := by omega
    calc
      jacobiSym m p = jacobiSym (m.natAbs : ℤ) p := congrArg (fun a => jacobiSym a p) hmpos
      _ = _ := jacobiSym.quadratic_reciprocity_one_mod_four hmod hp
  · have hmod : m.natAbs % 4 = 3 := by omega
    have hodd : Odd m.natAbs := Nat.odd_iff.mpr (by omega)
    calc
      jacobiSym m p = jacobiSym (-(m.natAbs : ℤ)) p := congrArg (fun a => jacobiSym a p) hmneg
      _ = _ := by
        rw [jacobiSym.neg _ hp]
        rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp) with h1 | h3
        · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul,
            jacobiSym.quadratic_reciprocity_one_mod_four' hodd h1]
        · rw [ZMod.χ₄_nat_three_mod_four h3, jacobiSym.quadratic_reciprocity_three_mod_four hmod h3]
          ring

theorem eq_of_modEq_quadraticDiscriminant {m : ℤ} (hm : Squarefree m) (hm1 : m ≠ 1)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2)
    (h : (p : ZMod (quadraticDiscriminant m).natAbs) =
      (q : ZMod (quadraticDiscriminant m).natAbs)) :
    legendreSym p m = legendreSym q m  := by
  have hp' := (Fact.out : p.Prime).odd_of_ne_two hp
  have hq' := (Fact.out : q.Prime).odd_of_ne_two hq
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
  by_cases hm4 : m % 4 = 1
  · simp only [quadraticDiscriminant_def, if_pos hm4] at he
    rw [jacobi_mod_four_one hm4 hp', jacobi_mod_four_one hm4 hq']
    exact jacobiSym.mod_left' (by exact_mod_cast he)
  · simp only [quadraticDiscriminant_def, if_neg hm4, Int.natAbs_mul] at he
    change p % (4*m.natAbs) = q % (4*m.natAbs) at he
    exact (jacobiSym.mod_right m hp').trans ((congrArg (jacobiSym m) he).trans
      (jacobiSym.mod_right m hq').symm)

theorem eq_of_natModEq_quadraticDiscriminant {m : ℤ} (hm : Squarefree m) (hm1 : m ≠ 1)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2)
    (h : p ≡ q [MOD (quadraticDiscriminant m).natAbs]) :
    legendreSym p m = legendreSym q m  :=
  eq_of_modEq_quadraticDiscriminant hm hm1 hp hq ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h)

end legendreSym
