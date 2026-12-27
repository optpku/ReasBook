/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_RayCharacterBase
public import Mathlib.Order.Disjoint

@[expose] public section

noncomputable section

open scoped NumberField

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K]

theorem modulus_ext {𝔪 𝔫 : Modulus K}
    (hfin : 𝔪.finitePart = 𝔫.finitePart) (hinf : 𝔪.infinitePart = 𝔫.infinitePart) :
    𝔪 = 𝔫 := by
  cases 𝔪
  cases 𝔫
  cases hfin
  cases hinf
  rfl

instance instCommMonoid : CommMonoid (Modulus K) where
  mul 𝔪 𝔫 := ⟨𝔪.finitePart * 𝔫.finitePart,
    fun h ↦ (Ideal.mul_eq_bot.mp h).elim 𝔪.finitePart_ne_bot 𝔫.finitePart_ne_bot,
    𝔪.infinitePart ∪ 𝔫.infinitePart⟩
  one := Modulus.one K
  mul_assoc x y z := modulus_ext (mul_assoc ..) (Set.union_assoc ..)
  one_mul x := modulus_ext (Ideal.top_mul _) (Set.empty_union _)
  mul_one x := modulus_ext (Ideal.mul_top _) (Set.union_empty _)
  mul_comm x y := modulus_ext (mul_comm ..) (Set.union_comm ..)

/-- Divisibility of the finite parts, together with inclusion of the infinite parts. -/
instance instLE : LE (Modulus K) := ⟨Modulus.dvd⟩

instance instPreorder : Preorder (Modulus K) where
  le := Modulus.dvd
  le_refl x := ⟨_root_.dvd_refl x.finitePart, Set.Subset.rfl⟩
  le_trans _ _ _ h j := ⟨_root_.dvd_trans h.1 j.1, h.2.trans j.2⟩

instance instPartialOrder : PartialOrder (Modulus K) where
  le := Modulus.dvd
  le_refl x := ⟨_root_.dvd_refl x.finitePart, Set.Subset.rfl⟩
  le_trans _ _ _ h j := ⟨_root_.dvd_trans h.1 j.1, h.2.trans j.2⟩
  le_antisymm _ _ h j := modulus_ext
    (le_antisymm (Ideal.le_of_dvd j.1) (Ideal.le_of_dvd h.1))
    (Set.Subset.antisymm h.2 j.2)

instance instOrderBot : OrderBot (Modulus K) where
  bot := Modulus.one K
  bot_le x := by
    change (⊤ : Ideal (𝓞 K)) ∣ x.finitePart ∧ (∅ : Set (InfinitePlace K)) ⊆ x.infinitePart
    rw [← Ideal.one_eq_top]
    exact ⟨one_dvd _, Set.empty_subset _⟩

instance instSemilatticeSup [NumberField K] : SemilatticeSup (Modulus K) where
  __ := instPartialOrder
  sup x y := ⟨x.finitePart ⊓ y.finitePart, ne_bot_of_le_ne_bot
      (fun h ↦ (Ideal.mul_eq_bot.mp h).elim x.finitePart_ne_bot y.finitePart_ne_bot)
      Ideal.mul_le_inf, x.infinitePart ∪ y.infinitePart⟩
  le_sup_left x y := by
    change x.finitePart ∣ x.finitePart ⊓ y.finitePart ∧
      x.infinitePart ⊆ x.infinitePart ∪ y.infinitePart
    exact ⟨Ideal.dvd_iff_le.mpr inf_le_left, Set.subset_union_left⟩
  le_sup_right x y := by
    change y.finitePart ∣ x.finitePart ⊓ y.finitePart ∧
      y.infinitePart ⊆ x.infinitePart ∪ y.infinitePart
    exact ⟨Ideal.dvd_iff_le.mpr inf_le_right, Set.subset_union_right⟩
  sup_le x y z h j := by
    change x.finitePart ∣ z.finitePart ∧ x.infinitePart ⊆ z.infinitePart at h
    change y.finitePart ∣ z.finitePart ∧ y.infinitePart ⊆ z.infinitePart at j
    change x.finitePart ⊓ y.finitePart ∣ z.finitePart ∧
      x.infinitePart ∪ y.infinitePart ⊆ z.infinitePart
    exact ⟨Ideal.dvd_iff_le.mpr
      (le_inf (Ideal.le_of_dvd h.1) (Ideal.le_of_dvd j.1)), Set.union_subset h.2 j.2⟩

instance instSemilatticeInf [NumberField K] : SemilatticeInf (Modulus K) where
  __ := instPartialOrder
  inf x y := ⟨x.finitePart ⊔ y.finitePart, ne_bot_of_le_ne_bot x.finitePart_ne_bot
      le_sup_left, x.infinitePart ∩ y.infinitePart⟩
  inf_le_left x y := by
    change x.finitePart ⊔ y.finitePart ∣ x.finitePart ∧
      x.infinitePart ∩ y.infinitePart ⊆ x.infinitePart
    exact ⟨Ideal.dvd_iff_le.mpr le_sup_left, Set.inter_subset_left⟩
  inf_le_right x y := by
    change x.finitePart ⊔ y.finitePart ∣ y.finitePart ∧
      x.infinitePart ∩ y.infinitePart ⊆ y.infinitePart
    exact ⟨Ideal.dvd_iff_le.mpr le_sup_right, Set.inter_subset_right⟩
  le_inf x y z h j := by
    change x.finitePart ∣ y.finitePart ∧ x.infinitePart ⊆ y.infinitePart at h
    change x.finitePart ∣ z.finitePart ∧ x.infinitePart ⊆ z.infinitePart at j
    change x.finitePart ∣ y.finitePart ⊔ z.finitePart ∧
      x.infinitePart ⊆ y.infinitePart ∩ z.infinitePart
    exact ⟨Ideal.dvd_iff_le.mpr
      (sup_le (Ideal.le_of_dvd h.1) (Ideal.le_of_dvd j.1)), Set.subset_inter h.2 j.2⟩

/-- The finite part of a product of moduli is the product of the finite parts. -/
theorem finitePart_mul (𝔪 𝔫 : Modulus K) :
    (𝔪 * 𝔫).finitePart = 𝔪.finitePart * 𝔫.finitePart := rfl

/-- The infinite part of a product of moduli is the union of the infinite parts. -/
theorem infinitePart_mul (𝔪 𝔫 : Modulus K) :
    (𝔪 * 𝔫).infinitePart = 𝔪.infinitePart ∪ 𝔫.infinitePart := rfl

/-- The finite part of the unit modulus is the unit ideal. -/
theorem finitePart_one : (1 : Modulus K).finitePart = ⊤ := rfl

/-- The infinite part of the unit modulus is empty. -/
theorem infinitePart_one : (1 : Modulus K).infinitePart = ∅ := rfl

/-- Rewriting form of the divisibility ordering of moduli: `𝔪 ≤ 𝔫` holds exactly when
`𝔪₀ ∣ 𝔫₀` and `𝔪_∞ ⊆ 𝔫_∞`. -/
theorem le_def (𝔪 𝔫 : Modulus K) :
    𝔪 ≤ 𝔫 ↔ 𝔪.finitePart ∣ 𝔫.finitePart ∧ 𝔪.infinitePart ⊆ 𝔫.infinitePart := Iff.rfl

theorem le_iff_dvd (𝔪 𝔫 : Modulus K) : 𝔪 ≤ 𝔫 ↔ 𝔪 ∣ 𝔫 := le_def 𝔪 𝔫

/-- The unit modulus is the bottom element of the divisibility order. -/
theorem bot_eq_one : (⊥ : Modulus K) = 1 := rfl

theorem disjoint_iff_gcd_eq_one [NumberField K] (𝔪 𝔫 : Modulus K) : Disjoint 𝔪 𝔫 ↔ 𝔪 ⊓ 𝔫 = 1 := disjoint_iff

/-- The finite part of a least common multiple is the intersection of the finite parts. -/
theorem finitePart_sup [NumberField K] (𝔪 𝔫 : Modulus K) :
    (𝔪 ⊔ 𝔫).finitePart = 𝔪.finitePart ⊓ 𝔫.finitePart := rfl

/-- The infinite part of a least common multiple is the union of the infinite parts. -/
theorem infinitePart_sup [NumberField K] (𝔪 𝔫 : Modulus K) :
    (𝔪 ⊔ 𝔫).infinitePart = 𝔪.infinitePart ∪ 𝔫.infinitePart := rfl

/-- The finite part of a greatest common divisor is the sum of the finite parts. -/
theorem finitePart_inf [NumberField K] (𝔪 𝔫 : Modulus K) :
    (𝔪 ⊓ 𝔫).finitePart = 𝔪.finitePart ⊔ 𝔫.finitePart := rfl

/-- The infinite part of a greatest common divisor is the intersection of the infinite parts. -/
theorem infinitePart_inf [NumberField K] (𝔪 𝔫 : Modulus K) :
    (𝔪 ⊓ 𝔫).infinitePart = 𝔪.infinitePart ∩ 𝔫.infinitePart := rfl

/-- A modulus divides its product with any modulus on the right. -/
theorem le_mul_right (𝔪 𝔫 : Modulus K) : 𝔪 ≤ 𝔪 * 𝔫 := ⟨⟨𝔫.finitePart, rfl⟩, Set.subset_union_left⟩

/-- A modulus divides its product with any modulus on the left. -/
theorem le_mul_left (𝔪 𝔫 : Modulus K) : 𝔫 ≤ 𝔪 * 𝔫 := ⟨⟨𝔪.finitePart, mul_comm _ _⟩, Set.subset_union_right⟩

/-- For relatively prime moduli, their least common multiple is their product. -/
theorem sup_eq_mul_of_disjoint [NumberField K] {𝔪 𝔫 : Modulus K}
    (h : Disjoint 𝔪 𝔫) : 𝔪 ⊔ 𝔫 = 𝔪 * 𝔫 := by
  have hinf : 𝔪 ⊓ 𝔫 = 1 := (disjoint_iff_gcd_eq_one 𝔪 𝔫).mp h
  have hc : IsCoprime 𝔪.finitePart 𝔫.finitePart :=
    Ideal.isCoprime_iff_sup_eq.mpr (congrArg finitePart hinf)
  exact modulus_ext (Ideal.mul_eq_inf_of_isCoprime hc).symm rfl

end Modulus

end NumberField
