/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Reduction
public import NumberFields_Keune_2023.Ch16.Definition_16_88
public import NumberFields_Keune_2023.Ch16.Remark_16_86

/-! # Proposition 16.59 · Keune, *Number Fields* -/

@[expose] public noncomputable section

namespace GaussianInt
open Quartic

/-- The fourth Hilbert symbol at (λ), with the arithmetic Artin convention.
It is evaluated here only on nonzero elements. -/
def quarticHilbertSymbol (α β : GaussianInt) : GaussianIntˣ :=
  pairing.toFun (uOf α) (uOf β)

theorem quarticHilbert_symbol_primary {α β : GaussianInt}
    (hα : IsPrimary α) (hβ : IsPrimary β) :
    quarticHilbertSymbol α β =
      (-1 : GaussianIntˣ) ^ ((Zsqrtd.norm α - 1) / 4 * ((Zsqrtd.norm β - 1) / 4)) := by
  obtain ⟨⟨j,k⟩,ha,_⟩ := existsUnique_primary_exponents_mod_lambda_seven α hα
  obtain ⟨⟨l,n⟩,hb,_⟩ := existsUnique_primary_exponents_mod_lambda_seven β hβ
  obtain ⟨_,_,_,ha₁,ha₂⟩ := (isPrimary_iff_re_im α).mp hα
  obtain ⟨_,_,_,hb₁,hb₂⟩ := (isPrimary_iff_re_im β).mp hβ
  have h1 : ((Zsqrtd.norm α - 1) / 4) % 2 = (j.val:ℤ) % 2 := by
    have he := (exponents ha₁ ha₂ j k ha).1
    omega
  have h2 : ((Zsqrtd.norm β - 1) / 4) % 2 = (l.val:ℤ) % 2 := by
    have he := (exponents hb₁ hb₂ l n hb).1
    omega
  have he : (((Zsqrtd.norm α - 1) / 4) * ((Zsqrtd.norm β - 1) / 4)) % 2 =
      ((↑(j.val*l.val):ℤ) % 2) := by
    rw [Nat.cast_mul,Int.mul_emod,h1,h2,← Int.mul_emod]
  have hu : (-1:GaussianIntˣ) ^ (2:ℤ) = 1 := (zpow_natCast _ 2).trans (by decide)
  unfold quarticHilbertSymbol
  rw [prod_value (j:=j) (k:=k) (l:=l) (n:=n) hα hβ ha hb,← zpow_natCast]
  exact (zpow_eq_zpow_emod _ hu).trans
    ((congrArg (fun v : ℤ => (-1:GaussianIntˣ) ^ v) he.symm).trans
      (zpow_eq_zpow_emod _ hu).symm)

theorem quarticHilbert_symbol_primary_at_iota {β : GaussianInt} (hβ : IsPrimary β) :
    quarticHilbertSymbol Zsqrtd.sqrtd β = iota ^ ((Zsqrtd.norm β - 1) / 4) := by
  obtain ⟨⟨j,k⟩,h,_⟩ := existsUnique_primary_exponents_mod_lambda_seven β hβ
  obtain ⟨_,_,_,ha,hb⟩ := (isPrimary_iff_re_im β).mp hβ
  exact (i_value (j:=j) (k:=k) hβ h).trans (mod_four (exponents ha hb j k h).1.symm)

theorem quarticHilbert_symbol_primary_at_iota_eq_pow_neg {β : GaussianInt} {a b : ℤ}
    (hβ : IsPrimary β) (ha : β.re = 1 + 2 * a) (hb : β.im = 2 * b) :
    quarticHilbertSymbol Zsqrtd.sqrtd β = iota ^ (-(a : ℤ)) := by
  obtain ⟨⟨j,k⟩,h,_⟩ := existsUnique_primary_exponents_mod_lambda_seven β hβ
  exact (i_value (j:=j) (k:=k) hβ h).trans (mod_four (exponents ha hb j k h).2.1.symm)

theorem quarticHilbert_symbol_primary_at_lambda {β : GaussianInt} {a b : ℤ}
    (hβ : IsPrimary β) (ha : β.re = 1 + 2 * a) (hb : β.im = 2 * b) (hab : a ≡ b [ZMOD 2]) :
    quarticHilbertSymbol (1 + Zsqrtd.sqrtd) β = iota ^ ((a - b - 2 * b ^ 2) / 2) := by
  obtain ⟨⟨j,k⟩,h,_⟩ := existsUnique_primary_exponents_mod_lambda_seven β hβ
  exact (lambda_value_on_primary (j:=j) (k:=k) hβ h).trans
    (mod_four (exponents ha hb j k h).2.2.symm)

end GaussianInt
