/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Definition_16_42
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Theorem 16.31 · Keune, *Number Fields* -/

@[expose] public section

namespace SteinbergSymbol

variable {K : Type u} [Field K]

theorem neg_ne_zero (a : Kˣ) : (-(a : K)) ≠ 0 := _root_.neg_ne_zero.mpr a.ne_zero

def neg (a : Kˣ) : Kˣ := Units.mk0 (-(a : K)) (neg_ne_zero a)

theorem coe_neg (a : Kˣ) : ((neg a : Kˣ) : K) = -(a : K) := rfl

variable (K)

theorem negOne_ne_zero : (-1 : K) ≠ 0 := _root_.neg_ne_zero.mpr one_ne_zero

def negOne : Kˣ := Units.mk0 (-1) (negOne_ne_zero K)

theorem coe_negOne : ((negOne K : Kˣ) : K) = -1 := rfl

variable {K}

def add (a b : Kˣ) (h : (a : K) + (b : K) ≠ 0) : Kˣ := Units.mk0 ((a : K) + (b : K)) h

theorem coe_add (a b : Kˣ) (h : (a : K) + (b : K) ≠ 0) :
    ((add a b h : Kˣ) : K) = (a : K) + (b : K) := rfl

private theorem div_left {A : Type v} [CommGroup A] (s : SteinbergSymbol K A) (a b c : Kˣ) :
    s.toFun (a / b) c = s.toFun a c / s.toFun b c := by
  change (s.toMonoidHom (a / b)) c = _
  rw [map_div]
  rfl

private theorem div_right {A : Type v} [CommGroup A] (s : SteinbergSymbol K A) (a b c : Kˣ) :
    s.toFun a (b / c) = s.toFun a b / s.toFun a c := map_div (s.toMonoidHom a) b c

theorem neg_mul_self {A : Type v} [CommGroup A] (s : SteinbergSymbol K A) (a : Kˣ) :
    s.toFun (neg a) a = 1 := by
  by_cases ha : a = 1
  · subst a
    exact s.toFun_one_right _
  have hi : a⁻¹ ≠ 1 := by simpa using ha
  have he : neg a = oneSub a ha / oneSub a⁻¹ hi := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val, coe_neg, coe_oneSub, Units.val_inv_eq_inv_val]
    have hne : 1 - (a : K)⁻¹ ≠ 0 := by
      simpa only [Units.val_inv_eq_inv_val] using (oneSub_ne_zero a⁻¹ hi)
    apply (eq_div_iff hne).mpr
    field_simp
    ring
  have h := s.steinberg a⁻¹ hi
  change (s.toMonoidHom (oneSub a⁻¹ hi)) a⁻¹ = 1 at h
  rw [map_inv, inv_eq_one] at h
  rw [he, div_left, s.steinberg, show s.toFun (oneSub a⁻¹ hi) a = 1 from h, div_one]

theorem swap_eq_inv {A : Type v} [CommGroup A] (s : SteinbergSymbol K A) (a b : Kˣ) :
    s.toFun b a = (s.toFun a b)⁻¹ := by
  have hl : neg (a * b) = neg a * b := Units.ext (by simp [coe_neg])
  have hn (z : Kˣ) : neg z = negOne K * z := Units.ext (by simp [coe_neg, coe_negOne])
  have h := s.neg_mul_self (a * b)
  rw [hl, s.map_mul_left, s.map_mul_right, s.map_mul_right, s.neg_mul_self, one_mul,
    hn a, s.map_mul_left] at h
  have hb := s.neg_mul_self b
  rw [hn b, s.map_mul_left] at hb
  apply eq_inv_of_mul_eq_one_left
  calc
    s.toFun b a * s.toFun a b = (s.toFun b a * s.toFun a b) * (s.toFun (negOne K) b * s.toFun b b) := by rw [hb, mul_one]
    _ = 1 := by simpa only [mul_assoc, mul_left_comm, mul_comm] using h

theorem self_eq_negOne {A : Type v} [CommGroup A] (s : SteinbergSymbol K A) (a : Kˣ) :
    s.toFun a a = s.toFun a (negOne K) := by
  have he : a = neg a * negOne K := Units.ext (by simp [coe_neg, coe_negOne])
  calc
    s.toFun a a = s.toFun a (neg a * negOne K) := congrArg _ he
    _ = _ := by rw [s.map_mul_right, s.swap_eq_inv (neg a) a, s.neg_mul_self, inv_one, one_mul]

theorem self_add {A : Type v} [CommGroup A] (s : SteinbergSymbol K A) (a b : Kˣ)
    (h : (a : K) + (b : K) ≠ 0) :
    s.toFun a b = s.toFun a (add a b h) * s.toFun (add a b h) b * s.toFun (add a b h) (negOne K) := by
  let c := add a b h
  have hin : ((b / c : Kˣ) : K) + ((a / c : Kˣ) : K) = 1 := by
    simp only [Units.val_div_eq_div_val, c, coe_add]
    rw [← add_div, add_comm (b : K) a, div_self h]
  have e := s.steinberg_add_eq_one hin
  rw [div_left, div_right, div_right, div_eq_one, div_eq_div_iff_mul_eq_mul] at e
  have hc : s.toFun c c * s.toFun c (negOne K) = 1 := by
    rw [s.self_eq_negOne, ← s.map_mul_right, show negOne K * negOne K = 1 from
      Units.ext (by simp [coe_negOne]), s.toFun_one_right]
  calc
    s.toFun a b = (s.toFun a b * s.toFun c c) * s.toFun c (negOne K) := by rw [mul_assoc, hc, mul_one]
    _ = _ := by rw [e]; ac_rfl

end SteinbergSymbol
