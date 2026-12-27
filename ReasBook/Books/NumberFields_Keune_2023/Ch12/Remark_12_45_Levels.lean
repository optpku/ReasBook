/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Project

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

def level (v : Valuation E ℤᵐ⁰) (P : E →+ E) (G : Type) [CommGroup G]
    [MulSemiringAction G E] (c : ℤᵐ⁰) : AddSubgroup E where
  carrier := {x | ∀ g : G, v (P (g • x)) ≤ c}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro x y hx hy g
    rw [smul_add,map_add]
    exact v.map_add_le (hx g) (hy g)
  neg_mem' := by intro x hx g; simpa using hx g

set_option maxHeartbeats 1200000 in
lemma levels (v : Valuation E ℤᵐ⁰) (hv : ∀ (g : G) (x : E), v (g • x) = v x)
    (P : E →+ E) (C : ℤᵐ⁰) (hc : 1 ≤ C)
    (hb : ∀ x, v (P x) ≤ C * v x)
    (hh : ∀ (g : G) x, v (P (g • P x)) ≤ v (P x))
    (hs : ∀ x, ∑ g : G, g • P (g⁻¹ • x) = x) :
    ∃ L : ℕ → AddSubgroup E, Antitone L ∧
      (∀ n x, x ∈ L n → ∀ g : G, g • x ∈ L n) ∧
      (∀ n x, x ∈ L n → P x ∈ L n) ∧
      (∀ n x, x ∈ L n → ∀ y, y ∈ L 0 → x*y ∈ L (n+1)) ∧
      (∀ n, ∃ r : ℤᵐ⁰, 0 < r ∧ ∀ x, v x ≤ r → x ∈ L n) ∧
      (∀ x, x ∈ L 0 → v x < 1) ∧ (∀ x, (∀ n,x ∈ L n) → x = 0) ∧
      (∀ x, x ∈ L 0 → ∀ y, v y ≤ v x → x*y ∈ L 0) := by
  let b := WithZero.exp (-1:ℤ)
  have hb0 : 0 < b := by exact pos_of_ne_zero WithZero.exp_ne_zero
  have hb1 : b < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by decide)
  have hc0 : 0 < C := zero_lt_one.trans_le hc
  let r := b / C
  have hr : 0 < r := div_pos hb0 hc0
  have hr1 : r < 1 := (div_lt_iff₀ hc0).mpr (by rw [one_mul]; exact hb1.trans_le hc)
  let L := fun n : ℕ => level v P G (r*b^n)
  have ha : Antitone L := by
    intro m n h x hx g
    exact (hx g).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hb0.le hb1.le h) hr.le)
  have bound (n) (x) (hx : x ∈ L n) : v x ≤ r*b^n := by
    rw [← hs x]
    apply v.map_sum_le
    intro g _
    rw [hv]; exact hx _
  refine ⟨L,ha,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n x hx g h; rw [← mul_smul]; exact hx _
  · intro n x hx g
    exact (hh g x).trans (by simpa using hx 1)
  · intro n x hx y hy g
    refine (hb _).trans ?_
    rw [hv,map_mul]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul (bound n x hx) (bound 0 y hy) zero_le zero_le) hc0.le
    rw [pow_zero,mul_one,← mul_assoc C (r*b^n) r, mul_right_comm C (r*b^n) r, show C*r = b from mul_div_cancel₀ _ hc0.ne',
      mul_comm b, mul_assoc r,← pow_succ] at h
    exact h
  · intro n
    refine ⟨r*b^n/C,div_pos (mul_pos hr (pow_pos hb0 _)) hc0,?_⟩
    intro x hx g
    apply (hb _).trans
    rw [hv,mul_comm]
    exact (le_div_iff₀ hc0).mp hx
  · intro x hx; exact (bound 0 x hx).trans_lt (by simpa using hr1)
  · intro x hx
    by_contra h
    have h0 := pos_of_ne_zero ((map_ne_zero v).mpr h)
    let n := (WithZero.log (v x / r)).natAbs + 1
    have hn : b^n < v x / r := by
      change WithZero.exp (n • (-1 : ℤ)) < v x / r
      apply lt_of_lt_of_eq _ (WithZero.exp_log (div_pos h0 hr).ne')
      apply WithZero.exp_lt_exp.mpr
      rw [nsmul_eq_mul]; dsimp [n];omega
    exact (not_lt_of_ge (bound n x (hx n))) (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp hn)
  · intro x hx y hy g
    apply (hb _).trans
    rw [hv,map_mul,pow_zero,mul_one]
    have h : v x ≤ r := by simpa using bound 0 x hx
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h (hy.trans h) zero_le hr.le) hc0.le).trans ?_
    rw [← mul_assoc, show C*r = b from mul_div_cancel₀ _ hc0.ne']
    exact mul_le_of_le_one_left hr.le hb1.le

end NFLocal
