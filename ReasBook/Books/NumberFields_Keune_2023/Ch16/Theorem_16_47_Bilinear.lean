/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Uniformizer
public import NumberFields_Keune_2023.Ch16.Theorem_16_43

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable {A : Type u} [CommGroup A]

lemma pair_power (S : SteinbergSymbol F A) (a b : Fˣ) (i : ℤ) :
    S.toFun (a^i) b = S.toFun a b ^ i := by
  change S.toMonoidHom (a^i) b = (S.toMonoidHom a b)^i
  rw [map_zpow]
  rfl

/-- Bilinearity and SS4–SS6 reduce an arbitrary pair to the two
cases of the book. Here i and j are logarithms, not additive orders. -/
lemma split_pair (S : SteinbergSymbol F A) (a b π u w : Fˣ) (i j : ℤ)
    (hu : u = a * π ^ i) (hw : w = b * π ^ j) (huw : S.toFun u w = 1) :
    S.toFun a b = S.toFun π (-1) ^ (i * j) * S.toFun π w ^ (-i) * S.toFun π u ^ j := by
  have h1 : a = u * π^(-i) := by rw [hu, zpow_neg, mul_inv_cancel_right]
  have h2 : b = w * π^(-j) := by rw [hw, zpow_neg, mul_inv_cancel_right]
  have hR (x y : Fˣ) (k : ℤ) : S.toFun x (y^k) = S.toFun x y ^ k :=
    map_zpow (S.toMonoidHom x) y k
  have h3 : SteinbergSymbol.negOne F = (-1:Fˣ) := Units.ext rfl
  rw [h1,h2,S.map_mul_left,pair_power,S.map_mul_right,S.map_mul_right,huw,one_mul,
    hR,hR,S.swap_eq_inv π u,S.self_eq_negOne,h3,mul_zpow,← zpow_mul,neg_mul_neg,
    mul_comm j i,inv_zpow,zpow_neg _ j,inv_inv]
  ac_rfl

lemma unit_formula (a b π u w : Fˣ) (i j : ℤ) (hu : u = a * π ^ i) (hw : w = b * π ^ j) :
    (-1:Fˣ)^(i*j) * b^(-i) * a^j = (-1:Fˣ)^(i*j) * w^(-i) * u^j := by
  rw [hu,hw,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,mul_neg,mul_comm j i,zpow_neg]
  simp only [mul_assoc]
  congr 1
  congr 1
  rw [mul_left_comm,zpow_neg π,inv_mul_cancel,mul_one]

lemma tame_of_units (v : Valuation F ℤᵐ⁰)
    (S : SteinbergSymbol F (IsLocalRing.ResidueField v.valuationSubring)ˣ)
    (π : Fˣ) (hπ : v (π : F) = WithZero.exp (-1 : ℤ))
    (hu : ∀ u w : v.valuationSubring.unitGroup, S.toFun u w = 1)
    (hp : ∀ w : v.valuationSubring.unitGroup,
      S.toFun π w = v.valuationSubring.unitGroupToResidueFieldUnits w)
    (a b : Fˣ) : S.toFun a b = v.tameSymbol a b := by
  let i := WithZero.log (v (a:F))
  let j := WithZero.log (v (b:F))
  let δ : v.valuationSubring.unitGroup := ⟨-1, by
    rw [v.mem_unitGroup_iff,Units.val_neg,Units.val_one,v.map_neg,map_one]⟩
  obtain ⟨u,hu'⟩ := unit_part v π hπ a
  obtain ⟨w,hw'⟩ := unit_part v π hπ b
  have ht : (⟨v.tameUnit a b, v.tameUnit_mem_unitGroup a b⟩ : v.valuationSubring.unitGroup) =
      δ ^ (i*j) * w ^ (-i) * u ^ j := by
    apply Subtype.ext
    exact unit_formula a b π u w i j hu' hw'
  have hδ := hp δ
  change S.toFun π (-1) = _ at hδ
  rw [split_pair S a b π u w i j hu' hw' (hu u w),hδ,hp w,hp u,v.tameSymbol_apply,ht,
    map_mul,map_mul,map_zpow,map_zpow,map_zpow]

end LocalField.NFTame
