/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Generators
public import NumberFields_Keune_2023.Ch16.Lemma_16_89
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

/- Coordinate and exponent table on the sixteen classes of 16.58. -/
set_option maxHeartbeats 1900000 in
lemma representative_table (j k : Fin 4) :
    let p := g₃ ^ j.val * g₄ ^ k.val
    let a := (p.re - 1) / 2
    let b := p.im / 2
    p.re = 1 + 2*a ∧ p.im = 2*b ∧
    (a + a^2 + b^2) % 4 = ((j.val:ℤ) + 2*k.val) % 4 ∧
    (-a) % 4 = ((j.val:ℤ) + 2*k.val) % 4 ∧
    ((a-b-2*b^2)/2) % 4 = (2*(j.val:ℤ) - k.val) % 4 := by
  fin_cases j <;> fin_cases k <;> decide +kernel

lemma norm_formula {β : GaussianInt} {a b : ℤ}
    (ha : β.re = 1 + 2 * a) (hb : β.im = 2 * b) :
    (Zsqrtd.norm β - 1) / 4 = a + a^2 + b^2 := by
  rw [Zsqrtd.norm_def,ha,hb]
  have h : (1+2*a)*(1+2*a) - (-1)*(2*b)*(2*b) - 1 = 4*(a + a^2 + b^2) := by ring
  rw [h]
  omega

set_option maxHeartbeats 1000000 in
lemma exponents {β : GaussianInt} {a b : ℤ} (ha : β.re = 1 + 2 * a) (hb : β.im = 2 * b)
    (j k : Fin 4) (h : ℓ ^ 7 ∣ β - g₃ ^ j.val * g₄ ^ k.val) :
    ((Zsqrtd.norm β - 1)/4) % 4 = ((j.val:ℤ) + 2*k.val) % 4 ∧
    (-a) % 4 = ((j.val:ℤ) + 2*k.val) % 4 ∧
    ((a-b-2*b^2)/2) % 4 = (2*(j.val:ℤ) - k.val) % 4 := by
  let p := g₃^j.val*g₄^k.val
  let c := (p.re-1)/2
  let d := p.im/2
  obtain ⟨hc,hd,hN,hi,hL⟩ := representative_table j k
  change p.re = 1+2*c at hc
  change p.im = 2*d at hd
  obtain ⟨⟨x,y⟩,he⟩ := h
  change β-p = _ at he
  rw [show ℓ^7 = (⟨8,-8⟩:GaussianInt) by decide] at he
  have hr := congrArg Zsqrtd.re he
  have him := congrArg Zsqrtd.im he
  simp [ha,hb,hc,hd] at hr him
  have h1 : a = c+4*(x+y) := by omega
  have h2 : b = d+4*(y-x) := by omega
  have h3 : a^2 = c^2 + 8 * (c*(x+y) + 2*(x+y)^2) := by rw [h1]; ring
  have h4 : b^2 = d^2 + 8 * (d*(y-x) + 2*(y-x)^2) := by rw [h2]; ring
  rw [norm_formula ha hb]
  refine ⟨Eq.trans ?_ hN,Eq.trans ?_ hi,Eq.trans ?_ hL⟩
  · change _ = (c+c^2+d^2) % 4
    omega
  · change _ = (-c) % 4
    omega
  · change _ = ((c-d-2*d^2)/2) % 4
    omega

end GaussianInt.Quartic
