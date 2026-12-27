/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_123_CRT
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import NumberFields_Keune_2023.ReasLib.Analysis.Real.SignCorrection
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant

@[expose] public noncomputable section
namespace NFCRT
open ZMod
variable {a b : ℕ} {r s : ℤ} [NeZero a] [NeZero b]

set_option maxHeartbeats 1200000 in
lemma odd_recip (hr : r % 4 = 1) (ha : a = r.natAbs) (n : ℕ) (hn : Odd n) :
    jacobiSym r n = jacobiSym n a := by
  have ho : Odd a := Nat.odd_iff.mpr (by omega)
  by_cases h : r < 0
  · have ha3 : a % 4 = 3 := by omega
    have e : r = -(a : ℤ) := by omega
    rw [e,jacobiSym.neg _ hn]
    rw [Nat.odd_iff] at hn
    rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with h1|h3
    · rw [χ₄_nat_one_mod_four h1,one_mul,jacobiSym.quadratic_reciprocity_one_mod_four' ho h1]
    · rw [χ₄_nat_three_mod_four h3,neg_one_mul,
        jacobiSym.quadratic_reciprocity_three_mod_four ha3 h3,neg_neg]
  · have e : r = (a : ℤ) := by omega
    rw [e,jacobiSym.quadratic_reciprocity_one_mod_four (show a % 4 = 1 by omega) hn]

set_option maxHeartbeats 1200000 in
lemma odd_eval (hr : r % 4 = 1) (ha : a = r.natAbs) (u : DirichletCharacter ℂ a)
    (hu : ∀ n : ℕ, Odd n → u n = (jacobiSym r n : ℂ)) (n : ℕ) :
    u n = (jacobiSym n a : ℂ) := by
  by_cases hn : Odd n
  · rw [hu n hn,odd_recip hr ha n hn]
  have h : Odd (n+a) := by rw [Nat.odd_iff] at *; omega
  have he := hu (n+a) h
  have ej : jacobiSym ((n:ℤ)+a) a = jacobiSym n a :=
    jacobiSym.mod_left' (Int.add_emod_right _ _)
  rw [odd_recip hr ha _ h,Nat.cast_add,ZMod.natCast_self,add_zero,Nat.cast_add,ej] at he
  exact he

set_option maxHeartbeats 1200000 in
lemma sign_factor (hr : r % 4 = 1) (ha : a = (quadraticDiscriminant r).natAbs)
    (hb : b = (quadraticDiscriminant s).natAbs) (hc : a.Coprime b)
    (u : DirichletCharacter ℂ a) (v : DirichletCharacter ℂ b)
    (hu : ∀ n : ℕ, Odd n → u n = (jacobiSym r n : ℂ))
    (hv : ∀ n : ℕ, Odd n → v n = (jacobiSym s n : ℂ)) :
    u b * v a = (Real.signCorrection r s : ℂ) := by
  rw [quadraticDiscriminant,if_pos hr] at ha
  have ho : Odd a := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym (quadraticDiscriminant s) a = jacobiSym s a := by
    unfold quadraticDiscriminant
    split
    · rfl
    · rw [jacobiSym.mul_left,jacobiSym.at_four ho,one_mul]
  have he : jacobiSym (quadraticDiscriminant s) a ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, ← hb]
    exact hc.symm
  rw [odd_eval hr ha u hu, hv a ho, ← hj,Real.signCorrection]
  have es : quadraticDiscriminant s < 0 ↔ s < 0 := by
    unfold quadraticDiscriminant; split <;> omega
  by_cases hs : s < 0
  · have eb : (b:ℤ) = -quadraticDiscriminant s := by omega
    rw [eb,jacobiSym.neg _ ho,← Int.cast_mul,mul_assoc,← sq,he,mul_one]
    by_cases h : r < 0
    · rw [χ₄_nat_three_mod_four (show a % 4 = 3 by omega),if_pos
        ⟨by exact_mod_cast h,by exact_mod_cast hs⟩]; norm_num
    · rw [χ₄_nat_one_mod_four (show a % 4 = 1 by omega),
        if_neg (fun z => h (by exact_mod_cast z.1))]; norm_num
  · have eb : (b:ℤ) = quadraticDiscriminant s := by omega
    rw [eb,← Int.cast_mul,← sq,he,if_neg (fun z => hs (by exact_mod_cast z.2))]
    norm_num
end NFCRT
