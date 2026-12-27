/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

universe u v w

namespace SteinbergSymbol

variable {K : Type u} [Field K]

theorem oneSub_ne_zero (a : Kˣ) (h : a ≠ 1) : (1 : K) - (a : K) ≠ 0 := by
  intro ha
  apply h
  exact Units.ext (sub_eq_zero.mp ha).symm

def oneSub (a : Kˣ) (h : a ≠ 1) : Kˣ := Units.mk0 (1 - (a : K)) (oneSub_ne_zero a h)

theorem coe_oneSub (a : Kˣ) (h : a ≠ 1) : (oneSub a h : K) = 1 - (a : K) := rfl

end SteinbergSymbol

structure SteinbergSymbol (K : Type u) (A : Type v) [Field K] [CommGroup A] where

  toFun : Kˣ → Kˣ → A

  map_mul_left : ∀ a₁ a₂ b : Kˣ, toFun (a₁ * a₂) b = toFun a₁ b * toFun a₂ b

  map_mul_right : ∀ a b₁ b₂ : Kˣ, toFun a (b₁ * b₂) = toFun a b₁ * toFun a b₂

  steinberg : ∀ (a : Kˣ) (h : a ≠ 1), toFun (SteinbergSymbol.oneSub a h) a = 1

namespace SteinbergSymbol

variable {K : Type u} {A : Type v} [Field K] [CommGroup A]

def ofMonoidHom (f : Kˣ →* (Kˣ →* A)) (hf : ∀ (a : Kˣ) (h : a ≠ 1), f (oneSub a h) a = 1) :
    SteinbergSymbol K A where
  toFun a b := f a b
  map_mul_left a₁ a₂ b := DFunLike.congr_fun (f.map_mul a₁ a₂) b
  map_mul_right a b₁ b₂ := (f a).map_mul b₁ b₂
  steinberg a h := hf a h

theorem ofMonoidHom_toFun (f : Kˣ →* (Kˣ →* A))
    (hf : ∀ (a : Kˣ) (h : a ≠ 1), f (oneSub a h) a = 1) (a b : Kˣ) :
    (ofMonoidHom f hf).toFun a b = f a b := rfl

def toMonoidHom (s : SteinbergSymbol K A) : Kˣ →* (Kˣ →* A) :=
  MonoidHom.mk' (fun a ↦ MonoidHom.mk' (s.toFun a) (s.map_mul_right a)) fun a b ↦
    MonoidHom.ext (s.map_mul_left a b)

theorem toMonoidHom_apply (s : SteinbergSymbol K A) (a b : Kˣ) :
    (s.toMonoidHom a) b = s.toFun a b := rfl

def map (s : SteinbergSymbol K A) {B : Type w} [CommGroup B] (f : A →* B) :
    SteinbergSymbol K B where
  toFun a b := f (s.toFun a b)
  map_mul_left a₁ a₂ b := by rw [s.map_mul_left, map_mul]
  map_mul_right a b₁ b₂ := by rw [s.map_mul_right, map_mul]
  steinberg a h := by rw [s.steinberg, map_one]

theorem map_toFun (s : SteinbergSymbol K A) {B : Type w} [CommGroup B] (f : A →* B) (a b : Kˣ) :
    (s.map f).toFun a b = f (s.toFun a b) := rfl

theorem steinberg_add_eq_one (s : SteinbergSymbol K A) {a b : Kˣ} (h : (a : K) + (b : K) = 1) :
    s.toFun b a = 1 := by
  have ha : a ≠ 1 := by
    rintro rfl
    exact b.ne_zero (by simpa using h)
  have hb : b = oneSub a ha := Units.ext (by rw [coe_oneSub]; exact eq_sub_of_add_eq' h)
  rw [hb]
  exact s.steinberg a ha

theorem toFun_one_left (s : SteinbergSymbol K A) (b : Kˣ) : s.toFun 1 b = 1 := by
  change (s.toMonoidHom 1) b = 1
  rw [map_one]
  rfl

theorem toFun_one_right (s : SteinbergSymbol K A) (a : Kˣ) : s.toFun a 1 = 1 := map_one (s.toMonoidHom a)

theorem spec (s : SteinbergSymbol K A) :
    (∀ a₁ a₂ b : Kˣ, s.toFun (a₁ * a₂) b = s.toFun a₁ b * s.toFun a₂ b) ∧
      (∀ a b₁ b₂ : Kˣ, s.toFun a (b₁ * b₂) = s.toFun a b₁ * s.toFun a b₂) ∧
        ∀ (a : Kˣ) (h : a ≠ 1), s.toFun (SteinbergSymbol.oneSub a h) a = 1 :=
  ⟨s.map_mul_left, s.map_mul_right, s.steinberg⟩

theorem toFun_inj {s t : SteinbergSymbol K A} (h : ∀ a b : Kˣ, s.toFun a b = t.toFun a b) :
    s = t := by
  cases s
  cases t
  congr
  funext a b
  exact h a b

end SteinbergSymbol
