/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Compare
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

variable (L : ℕ → AddSubgroup E) (ha : Antitone L)
    (hs : ∀ n x, x ∈ L n → ∀ g : G, g • x ∈ L n)
    (hm : ∀ n x, x ∈ L n → ∀ y, y ∈ L 0 → x * y ∈ L (n + 1))
    (P : E →+ E) (hp : ∀ n x, x ∈ L n → P x ∈ L n)
    (hP : ∀ x, ∑ g : G, g • P (g⁻¹ • x) = x)

include ha hs hm hp hP

set_option maxHeartbeats 1200000 in
lemma step_norm (x : E) (hx : ∀ g : G,g • x = x) (n : ℕ) (y : E)
    (hy : y-1 ∈ L 0) (he : x - prodG G y ∈ L n) :
    ∃ z : E,z-1 ∈ L 0 ∧ x - prodG G z ∈ L (n+1) := by
  let d := x-prodG G y
  have hd := hp n d he
  have hz : y + P d - 1 ∈ L 0 := by
    rw [add_sub_right_comm]; exact (L 0).add_mem hy (ha (Nat.zero_le n) hd)
  refine ⟨_,hz,?_⟩
  have h := compare L ha hs hm n _ _ hz hy (by simpa using hd)
  rw [add_sub_cancel_left] at h
  have ht := hP d
  have hi (g : G) : g⁻¹ • d = d := by simp [d,smul_sub,hx,prodG_invariant]
  simp only [hi] at ht
  rw [ht] at h
  convert (L (n+1)).neg_mem h using 1
  dsimp [d];ring

set_option maxHeartbeats 1200000 in
lemma step_diff (σ : G) (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ)
    (x : E) (hx : x-1 ∈ L 0) (hn : prodG G x = 1) (n : ℕ) (y : E)
    (hy : y-1 ∈ L 0) (he : σ • y - x*y ∈ L n) :
    ∃ z : E,z-1 ∈ L 0 ∧ σ • z - x*z ∈ L (n+1) := by
  let d := σ • y - x*y
  have ht : (∑ g : G,g • d) ∈ L (n+1) := by
    have h := compare L ha hs hm n (σ • y) (x*y) (by simpa [smul_sub,smul_one] using hs 0 _ hy σ)
      (mul_close L ha hm hx hy) he
    have h₁ : prodG G (σ • y) = prodG G y := by
      simp only [prodG,← mul_smul]
      exact Equiv.prod_comp (Equiv.mulRight σ) (fun g : G => g • y)
    have h₂ : prodG G (x*y) = prodG G y := by
      simp only [prodG,smul_mul',Finset.prod_mul_distrib]
      exact congrArg (· * prodG G y) hn |>.trans (one_mul _)
    rw [h₁,h₂,sub_self,zero_sub] at h
    exact (L _).neg_mem_iff.mp h
  obtain ⟨w,hw,h⟩ := difference P hP (L n) (hs n) (hp n) σ hσ d he
  refine ⟨y-w,?_,?_⟩
  · rw [sub_right_comm]; exact (L 0).sub_mem hy (ha (Nat.zero_le n) hw)
  · rw [smul_sub]
    convert (L (n+1)).add_mem (hp _ _ ht) (hm n w hw _ hx) using 1
    dsimp [d] at h
    linear_combination -h

end NFLocal
