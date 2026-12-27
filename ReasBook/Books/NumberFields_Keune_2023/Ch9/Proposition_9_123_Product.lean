/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_123_Reciprocity

@[expose] public noncomputable section
namespace NFCRT
variable {a b : ℕ} {r s : ℤ} [NeZero a] [NeZero b] [NeZero (Nat.lcm a b)]

lemma gauss_product (ha : a = (quadraticDiscriminant r).natAbs)
    (hb : b = (quadraticDiscriminant s).natAbs)
    (hc : IsCoprime (quadraticDiscriminant r) (quadraticDiscriminant s))
    (u : DirichletCharacter ℂ a) (v : DirichletCharacter ℂ b)
    (hu : ∀ n : ℕ, Odd n → u n = (jacobiSym r n : ℂ))
    (hv : ∀ n : ℕ, Odd n → v n = (jacobiSym s n : ℂ)) :
    gaussSum u ZMod.stdAddChar * gaussSum v ZMod.stdAddChar =
      Real.signCorrection r s * gaussSum (u.mul v) ZMod.stdAddChar := by
  have h : a.Coprime b := by rw [ha,hb]; exact Int.isCoprime_iff_nat_coprime.mp hc
  have e : u b * v a = (Real.signCorrection r s : ℂ) := by
    by_cases hr : r % 4 = 1
    · exact sign_factor hr ha hb h u v hu hv
    have hs : s % 4 = 1 := by
      by_contra hn
      rw [quadraticDiscriminant,quadraticDiscriminant,if_neg hr,if_neg hn] at hc
      obtain ⟨x,y,hxy⟩ := hc
      have : (4 : ℤ) ∣ 1 := ⟨x*r+y*s,by rw [← hxy]; ring⟩
      norm_num at this
    rw [mul_comm,sign_factor hs hb ha h.symm v u hv hu]
    simp only [Real.signCorrection,and_comm]
  rw [gaussian u v h,e,← mul_assoc]
  unfold Real.signCorrection
  split <;> simp
end NFCRT
