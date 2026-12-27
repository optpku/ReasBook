/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Powers
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public noncomputable section
universe u v w
namespace NFMeta
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Finset
variable {p q s : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {V : Type w}
    [AddCommGroup V] [Module R V]

variable (A : ZMod p → Module.End R V) (T : Fin q → Module.End R V)
    (C : Fin s × Fin q ≃ Punct p) (e : Fin q)

lemma trace_zero (a : ZMod p) (ha : a ≠ 0) (x : V) (hx : ∑ i, A i x = 0) :
    ∑ i : ZMod p, A (a*i) x = 0 :=
  (Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun i => A i x)).trans hx

lemma punct_sum (a : ZMod p) (x : V) (h₀ : ∀ y, A 0 y = y)
    (hx : ∑ i, A i x = 0) :
    ∑ i : Punct p,A (a*i.val) x = (if a = 0 then p • x else 0) - x := by
  have h : ∑ i : ZMod p,A (a*i) x = if a = 0 then p • x else 0 := by
    split
    · next he => simp [he,h₀,ZMod.card]
    · next he => exact trace_zero A a he x hx
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0,mul_zero,h₀] at h
  rw [← h,add_sub_cancel_left]

def forward : (Fin s → V) →ₗ[R] (Punct p → V) where
  toFun v i := ∑ t : Fin s × Fin q,
    (A ((C t).val*i.val) (T t.2 (v t.1)) - T t.2 (v t.1))
  map_add' := by
    intro v w;ext i
    simp only [Pi.add_apply,map_add,add_sub_add_comm,Finset.sum_add_distrib]
  map_smul' := by
    intro c v;ext i
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum,smul_sub]

def backward : (Punct p → V) →ₗ[R] (Fin s → V) where
  toFun f j := ∑ i : Punct p,A (-((C (j,e)).val)*i.val) (f i)
  map_add' := by intro f g;ext i;simp [Finset.sum_add_distrib]
  map_smul' := by intro c v;ext i;simp [Finset.smul_sum]

end NFMeta
