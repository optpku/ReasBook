/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_129_Crossed

@[expose] public noncomputable section
universe u v w
open scoped Pointwise
open Module Finset
namespace Subgroup.NFTransfer
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommGroup A] {B : Type v} [AddCommGroup B]

set_option maxHeartbeats 2000000 in
def shift (A : Type u) [CommGroup A] (B : Type v) [AddCommGroup B] :
    A →* Module.End ℤ (A → B) where
  toFun a :=
    { toFun := fun f x => f (a⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    change f ((1 : A)⁻¹ * x) = f x
    rw [inv_one,one_mul]
  map_mul' a b := by
    ext f x
    change f ((a*b)⁻¹ * x) = f (b⁻¹ * (a⁻¹ * x))
    rw [mul_inv_rev,mul_assoc]

@[implicit_reducible]
def shiftMod (A : Type u) [CommGroup A] (B : Type v) [AddCommGroup B] :
    Module (MonoidAlgebra ℤ A) (A → B) :=
  Module.compHom (A → B)
    (MonoidAlgebra.lift ℤ (Module.End ℤ (A → B)) A (shift A B)).toRingHom

attribute [local instance] shiftMod

lemma eval (a : A) (f : A → B) (x : A) :
    (MonoidAlgebra.of ℤ A a • f) x = f (a⁻¹*x) := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ (A → B)) A (shift A B)
    (MonoidAlgebra.of ℤ A a) f) x = _
  rw [MonoidAlgebra.lift_of]
  rfl

variable {G : Type u} [Group G] [Fintype G] [Fintype (Abelianization G)]

set_option maxHeartbeats 2000000 in
lemma sum_zero (d : G → Abelianization G → B)
    (hd : ∀ g h x, d (g * h) x = d g x + d h ((Abelianization.of g)⁻¹ * x)) (g : G) :
    ∑ a : Abelianization G, d g a = 0 := by
  have hh : ∀ g h, d (g*h) = d g +
      MonoidAlgebra.of ℤ (Abelianization G) (Abelianization.of g) • d h := by
    intro x y
    funext a
    rw [Pi.add_apply,eval]
    exact hd x y a
  have ht := congrFun (trace_crossed d hh g) 1
  simp only [Finset.sum_apply,eval,mul_one,Pi.zero_apply] at ht
  exact (Equiv.sum_comp (Equiv.inv (Abelianization G)) (d g)).symm.trans ht

end Subgroup.NFTransfer
