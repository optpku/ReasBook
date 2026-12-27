/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_Sum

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

variable (h₀ : ∀ y, A 0 y = y) (ha : ∀ i j y, A i (A j y) = A (i + j) y)
    (ht : ∀ k j i y, T k (A ((C (j, e)).val * i) y) =
       A ((C (j, k)).val * i) (T k y))
    (he : ∀ y, T e y = y)

set_option maxHeartbeats 1200000 in
include h₀ ha he in
lemma left (v : Fin s → V) (hv : ∀ j k, ∑ i, A i (T k (v j)) = 0) :
    backward A C e (forward A T C v) = p • v := by
  classical
  funext j
  let a := (C (j,e)).val
  change (∑ i : Punct p, A (-a*i.val) (∑ t : Fin s × Fin q,
    (A ((C t).val*i.val) (T t.2 (v t.1)) - T t.2 (v t.1)))) = p • v j
  simp only [map_sum,map_sub,ha,← add_mul]
  rw [Finset.sum_comm]
  have H (t : Fin s × Fin q) :
      (∑ i : Punct p, (A ((-a + (C t).val)*i.val) (T t.2 (v t.1)) -
        A (-a*i.val) (T t.2 (v t.1)))) =
        if t = (j,e) then p • v j else 0 := by
    rw [Finset.sum_sub_distrib,punct_sum A _ _ h₀ (hv _ _),punct_sum A _ _ h₀ (hv _ _)]
    have hx : -a + (C t).val = 0 ↔ t = (j,e) := by
      rw [neg_add_eq_zero]
      exact ⟨fun h => C.injective (Subtype.ext h.symm),by rintro rfl;rfl⟩
    simp only [hx,neg_eq_zero,show a ≠ 0 from (C (j,e)).property,if_false,sub_sub_sub_cancel_right]
    split
    · next h => subst t;simp [he]
    · simp
  simp_rw [H]
  simp

set_option maxHeartbeats 1200000 in
include h₀ ha ht in
lemma right (f : Punct p → V) (hf : ∀ i, ∑ k, A k (f i) = 0)
    (hT : ∀ i k, T k (f i) = f i) :
    forward A T C (backward A C e f) = p • f := by
  classical
  funext i
  change (∑ t : Fin s × Fin q, (A ((C t).val*i.val)
    (T t.2 (∑ j : Punct p, A (-((C (t.1,e)).val)*j.val) (f j))) -
    T t.2 (∑ j : Punct p, A (-((C (t.1,e)).val)*j.val) (f j)))) = p • f i
  simp only [map_sum,neg_mul,← mul_neg,ht,hT,ha,← mul_add,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have H (j : Punct p) :
      (∑ t : Fin s × Fin q,
        (A ((C t).val * (i.val + -j.val)) (f j) - A ((C t).val * -j.val) (f j))) =
        if j = i then p • f i else 0 := by
    rw [← show (∑ t : Punct p, (A ((i.val + -j.val)*t.val) (f j) - A (-j.val*t.val) (f j))) =
      (∑ t : Fin s × Fin q,
        (A ((C t).val * (i.val + -j.val)) (f j) - A ((C t).val * -j.val) (f j))) by
        rw [← Equiv.sum_comp C]
        simp only [mul_comm]]
    rw [Finset.sum_sub_distrib,punct_sum A _ _ h₀ (hf _),punct_sum A _ _ h₀ (hf _)]
    have hx : i.val + -j.val = 0 ↔ j = i := by rw [← sub_eq_add_neg,sub_eq_zero,Subtype.val_inj,eq_comm]
    simp only [hx,neg_eq_zero,j.property,if_false,sub_sub_sub_cancel_right]
    split
    · next h => subst j;simp
    · simp
  simp_rw [H]
  simp

end NFMeta
