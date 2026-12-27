/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
open AddSubgroup

def pull (p : X → Y) : (Y → ℤ) →+ (X → ℤ) where
  toFun f x := f (p x)
  map_zero' := rfl
  map_add' _ _ := rfl
def weigh (r : Y → ℕ) : (Y → ℤ) →+ (Y → ℤ) where
  toFun f b := (r b : ℤ) * f b
  map_zero' := by ext; simp
  map_add' := by intros;ext;simp [mul_add]

set_option maxHeartbeats 1200000 in
lemma weigh_index (S : Y → Prop) [DecidablePred S] :
    (weigh (fun y => if S y then 2 else 1)).range.index = 2 ^ Nat.card {y // S y} := by
  let f : (Y → ℤ) →+ ({y // S y} → ZMod 2) :=
    { toFun := fun a y => (a y.val : ZMod 2)
      map_zero' := by ext;simp
      map_add' := by intros;ext;simp }
  have hs : Function.Surjective f := by
    intro g
    refine ⟨fun y => if h : S y then ((g ⟨y,h⟩).val : ℤ) else 0,?_⟩
    funext y
    simp [f,y.property]
  have h : (weigh (fun y => if S y then 2 else 1)).range = f.ker := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      change f _ = 0
      funext y
      simp [f,weigh,y.property,show (2 : ZMod 2) = 0 by decide]
    · intro ha
      refine ⟨fun y => if S y then a y / 2 else a y,?_⟩
      funext y
      by_cases hy : S y
      · have ht := congrFun (show f a = 0 from ha) ⟨y,hy⟩
        have hd : (2:ℤ) ∣ a y := (ZMod.intCast_zmod_eq_zero_iff_dvd (a y) 2).mp ht
        simpa [weigh,hy] using Int.mul_ediv_cancel' hd
      · simp [weigh,hy]
  rw [h]
  refine (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv).trans ?_
  simp [Nat.card_eq_fintype_card,ZMod.card]

lemma push_single {A : Type*} [AddCommGroup A] (g : (X → ℤ) →+ A) (f : X → ℤ) :
    g f = ∑ x : X, f x • g (Pi.single x 1) := by
  conv_lhs => rw [← Finset.univ_sum_single f,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← map_zsmul]
  congr 1
  ext y
  by_cases h : y = x <;> simp [h]

end NFGlobal
