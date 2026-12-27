/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_123_CRT
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public noncomputable section
namespace NFSign
open DirichletCharacter
variable {a b : ℕ} [NeZero a] [NeZero b] [NeZero (Nat.lcm a b)]

set_option maxHeartbeats 1400000 in
lemma split_inj (h : a.Coprime b) :
    Function.Injective (fun z : DirichletCharacter ℂ a × DirichletCharacter ℂ b =>
      z.1.mul z.2) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  let f := changeLevel (R := ℂ) (Nat.dvd_lcm_left a b)
  let g := changeLevel (R := ℂ) (Nat.dvd_lcm_right a b)
  change f x * g y = f u * g v at he
  have e : f (x/u) = g (v/y) := by
    rw [map_div,map_div,div_eq_div_iff_mul_eq_mul]
    rw [he,mul_comm (f u)]
  have hc : (x/u).FactorsThrough 1 := by
    rw [← h.gcd_eq_one]
    apply factorsThrough_gcd _ (v/y)
    unfold f g at e
    have hd := Nat.lcm_dvd_mul a b
    have t := congrArg (changeLevel (R := ℂ) hd) e
    rw [← changeLevel_trans,← changeLevel_trans] at t
    exact t
  obtain ⟨d,w,hw⟩ := hc
  rw [level_one w,map_one,div_eq_one] at hw
  subst x
  have hh := changeLevel_injective (R := ℂ) (Nat.dvd_lcm_right a b) (mul_left_cancel he)
  exact Prod.ext rfl hh

lemma split_surj (h : a.Coprime b) :
    Function.Surjective (fun z : DirichletCharacter ℂ a × DirichletCharacter ℂ b =>
      z.1.mul z.2) := by
  refine ((Nat.bijective_iff_injective_and_card _).mpr ⟨split_inj h,?_⟩).2
  rw [Nat.card_prod,card_eq_totient_of_hasEnoughRootsOfUnity,
    card_eq_totient_of_hasEnoughRootsOfUnity,card_eq_totient_of_hasEnoughRootsOfUnity,
    h.lcm_eq_mul,Nat.totient_mul h]

set_option maxHeartbeats 1400000 in
lemma split_props (h : a.Coprime b) (x : DirichletCharacter ℂ a)
    (y : DirichletCharacter ℂ b) (hq : (x.mul y).IsQuadratic) (hp : (x.mul y).IsPrimitive) :
    x.IsQuadratic ∧ y.IsQuadratic ∧ x.IsPrimitive ∧ y.IsPrimitive := by
  have e : (x^2).mul (y^2) = (1 : DirichletCharacter ℂ a).mul (1 : DirichletCharacter ℂ b) := by
    rw [DirichletCharacter.mul,DirichletCharacter.mul,map_pow,map_pow,← mul_pow,map_one,map_one,mul_one]
    exact hq.sq_eq_one
  have he : (x^2,y^2) = (1,1) := split_inj h e
  rw [Prod.mk.injEq] at he
  refine ⟨MulChar.isQuadratic_iff_sq_eq_one.mpr he.1,
    MulChar.isQuadratic_iff_sq_eq_one.mpr he.2,?_,?_⟩
  all_goals
    have d := conductor_mul_dvd_lcm_conductor (x.changeLevel (Nat.dvd_lcm_left a b))
      (y.changeLevel (Nat.dvd_lcm_right a b))
    rw [conductor_changeLevel,conductor_changeLevel] at d
    change (x.mul y).conductor ∣ _ at d
    rw [(isPrimitive_def _).mp hp] at d
    have dd := dvd_trans d (Nat.lcm_dvd_mul _ _)
    rw [h.lcm_eq_mul] at dd
  · exact Nat.dvd_antisymm x.conductor_dvd_level
      ((h.of_dvd_right y.conductor_dvd_level).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right a b) dd))
  · exact Nat.dvd_antisymm y.conductor_dvd_level
      ((h.symm.of_dvd_right x.conductor_dvd_level).dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left b a) dd))
end NFSign
