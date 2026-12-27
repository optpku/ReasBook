/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Phase
public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Split
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public noncomputable section
namespace NFSign
open DirichletCharacter Complex

def Good {a : ℕ} [NeZero a] (χ : DirichletCharacter ℂ a) : Prop :=
  (∃ r : ℝ, 0 < r ∧ gaussSum χ ZMod.stdAddChar =
    (r:ℂ) * (if χ (-1) = 1 then 1 else I)) ∧
  ∀ n : ℕ, Odd n → χ n =
    (jacobiSym a n : ℂ) * (if n%4 = 1 then 1 else χ (-1))

lemma quad_unit {a : ℕ} {χ : DirichletCharacter ℂ a} (hq : χ.IsQuadratic)
    (x : (ZMod a)ˣ) : χ x = 1 ∨ χ x = -1 := by
  apply sq_eq_one_iff.mp
  rw [← MulChar.pow_apply_coe,hq.sq_eq_one,MulChar.one_apply_coe]

lemma on_generator {a : ℕ} {χ : DirichletCharacter ℂ a} (hq : χ.IsQuadratic)
    (hne : χ ≠ 1) (g : (ZMod a)ˣ) (h : ∀ x, x ∈ Subgroup.zpowers g) :
    χ g = -1 := by
  refine (quad_unit hq g).resolve_left fun e => hne ?_
  apply MulChar.ext
  intro x
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp (h x)
  have he : χ.toUnitHom g = 1 := Units.ext e
  rw [← MulChar.coe_toUnitHom,map_zpow,he,one_zpow,Units.val_one,MulChar.one_apply_coe]

variable (p : ℕ) [hp : Fact p.Prime]
set_option maxHeartbeats 1300000 in
lemma prime_unique (ho : Odd p) (χ : DirichletCharacter ℂ p)
    (hq : χ.IsQuadratic) (hc : χ.IsPrimitive) : χ = leg p := by
  have he : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];obtain ⟨k,hk⟩ := ho; omega
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hn : χ ≠ 1 := by
    intro e
    have h := (isPrimitive_def χ).mp hc
    rw [e,conductor_one] at h
    exact hp.out.ne_one h.symm
  have hl : leg p ≠ 1 := (MulChar.ringHomComp_ne_one_iff
    (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr (quadraticChar_ne_one he)
  have eq : χ.toUnitHom g = (leg p).toUnitHom g := by
    apply Units.ext
    rw [MulChar.coe_toUnitHom,MulChar.coe_toUnitHom,on_generator hq hn g hg,leg,
      on_generator ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)) hl g hg]
  apply MulChar.ext
  intro x
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  rw [← MulChar.coe_toUnitHom,← MulChar.coe_toUnitHom,map_zpow,map_zpow,eq]

lemma leg_neg (ho : Odd p) : leg p (-1) = if p%4 = 1 then 1 else -1 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];obtain ⟨k,hk⟩ := ho; omega
  rw [leg,MulChar.ringHomComp_apply,quadraticChar_neg_one hc,ZMod.card,ZMod.χ₄_nat_eq_if_mod_four]
  simp [Nat.odd_iff.mp ho]

lemma leg_nat (n : ℕ) : leg p n = (jacobiSym n p : ℂ) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast]
  rfl

set_option maxHeartbeats 1300000 in
lemma leg_good (ho : Odd p) : Good (leg p) := by
  obtain ⟨m,h⟩ := ho
  have ho : Odd p := ⟨m,h⟩
  constructor
  · obtain ⟨r,hr,e⟩ := R_phase m h
    refine ⟨r,hr,?_⟩
    rw [G_eq_R p m h,e,leg_neg p ho]
    split <;> norm_num
  · intro n hn
    rw [leg_nat,leg_neg p ho]
    by_cases h1 : n%4 = 1
    · rw [if_pos h1,mul_one,jacobiSym.quadratic_reciprocity_one_mod_four h1 ho]
    rw [if_neg h1]
    by_cases h2 : p%4 = 1
    · rw [if_pos h2,mul_one,jacobiSym.quadratic_reciprocity_one_mod_four' hn h2]
    rw [if_neg h2]
    rw [Nat.odd_iff] at hn
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (show n%4 = 3 by omega) (show p%4 = 3 by omega)]
    simp
end NFSign
