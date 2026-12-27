/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_35_HilbertSymbol
public import NumberFields_Keune_2023.Ch16.Proposition_16_35
public import NumberFields_Keune_2023.Ch16.Theorem_16_25
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

noncomputable section

universe u

namespace HilbertSymbol

variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}

def IsSourceHilbertSymbol [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FiniteDimensional F E] [IsAbelianGalois F E]
    (S : HilbertSymbol F E n) : Prop :=
  (∃ ζ : F, IsPrimitiveRoot ζ n) ∧
    ∃ ψ : (T : Type u) → [Field T] → [Algebra F T] → [FiniteDimensional F T] →
        [IsAbelianGalois F T] → Fˣ →* Gal(T/F),
      LocalField.IsArtinFamily F ψ ∧ ∀ a : Fˣ, S.artin a = ψ E a

section LocalSymbol

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [IsAbelianGalois F E]

theorem index_ne_zero (S : HilbertSymbol F E n) : n ≠ 0 := by
  rintro rfl
  obtain ⟨π,hπ⟩ := LocalField.NFArtin.uniformizer F
  have hp : π = 1 := Units.ext ((algebraMap F E).injective (by
    simpa using (S.root_pow π).symm))
  rw [hp] at hπ
  have h0 := (LocalField.valuation_eq_zero_iff F 1).mpr (Subgroup.one_mem _)
  exact zero_ne_one (h0.symm.trans hπ)

theorem root_ne_zero (S : HilbertSymbol F E n) (b : Fˣ) : S.root b ≠ 0 := by
  intro hb
  have h := S.root_pow b
  rw [hb, zero_pow S.index_ne_zero] at h
  exact (map_ne_zero (algebraMap F E)).mpr b.ne_zero h.symm

theorem fixes_ratio (S : HilbertSymbol F E n) (hS : S.IsSourceHilbertSymbol)
    (σ : Gal(E/F)) {x : E} (hx : x ^ n = 1) : σ x = x := by
  obtain ⟨⟨ζ,hζ⟩,_⟩ := hS
  letI := NeZero.mk S.index_ne_zero
  obtain ⟨j,_,rfl⟩ := (hζ.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one hx
  rw [map_pow, AlgEquiv.commutes]

theorem value_of_root (S : HilbertSymbol F E n) (hS : S.IsSourceHilbertSymbol)
    (a b : Fˣ) {w : E} (hw : w ^ n = algebraMap F E (b : F)) :
    S.toFun a b = S.artin a w / w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact (map_ne_zero (algebraMap F E)).mpr b.ne_zero
      (hw.symm.trans (zero_pow S.index_ne_zero))
  have h : (w / S.root b) ^ n = 1 := by
    rw [div_pow, hw, S.root_pow, div_self ((map_ne_zero _).mpr b.ne_zero)]
  have he := S.fixes_ratio hS (S.artin a) h
  rw [map_div₀] at he
  rw [S.toFun_eq, div_eq_div_iff (S.root_ne_zero _) hw0]
  rw [mul_comm (S.artin a (S.root b))]
  exact ((div_eq_div_iff ((map_ne_zero _).mpr (S.root_ne_zero b)) (S.root_ne_zero b)).mp he).symm

theorem mul_left (S : HilbertSymbol F E n) (hS : S.IsSourceHilbertSymbol) (α₁ α₂ β : Fˣ) :
    S.toFun (α₁ * α₂) β = S.toFun α₁ β * S.toFun α₂ β := by
  obtain ⟨ψ,_,h⟩ := hS.2
  have hh : S.artin (α₁ * α₂) = S.artin α₁ * S.artin α₂ := by
    rw [h, h, h, map_mul]
  have he : S.artin α₂ (S.root β) = S.toFun α₂ β * S.root β := by
    rw [S.toFun_eq, div_mul_cancel₀ _ (S.root_ne_zero β)]
  rw [S.toFun_eq, hh, AlgEquiv.mul_apply, he, map_mul,
    S.fixes_ratio hS _ (S.toFun_pow_eq_one α₂ β), mul_div_assoc, ← S.toFun_eq,
    mul_comm]

theorem mul_right (S : HilbertSymbol F E n) (hS : S.IsSourceHilbertSymbol) (α β₁ β₂ : Fˣ) :
    S.toFun α (β₁ * β₂) = S.toFun α β₁ * S.toFun α β₂ := by
  have h : (S.root β₁ * S.root β₂)^n = algebraMap F E ((β₁ * β₂ : Fˣ) : F) := by
    rw [mul_pow, S.root_pow, S.root_pow, Units.val_mul, map_mul]
  rw [S.value_of_root hS _ _ h, map_mul,
    S.toFun_eq, S.toFun_eq, div_mul_div_comm]

end LocalSymbol

section LocalSymbol

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [IsAbelianGalois F E]

def toBiHom (S : HilbertSymbol F E n) (hS : S.IsSourceHilbertSymbol) : Fˣ →* (Fˣ →* E) where
  toFun a :=
    { toFun := fun b ↦ S.toFun a b
      map_one' := by
        have h : (1:E)^n = algebraMap F E ((1:Fˣ) : F) := by simp
        rw [S.value_of_root hS _ _ h, map_one, div_one]
      map_mul' := S.mul_right hS a }
  map_one' := by
    ext b
    change S.toFun 1 b = 1
    obtain ⟨ψ,_,h⟩ := hS.2
    rw [S.toFun_eq, h, map_one]
    exact div_self (S.root_ne_zero b)
  map_mul' a₁ a₂ := MonoidHom.ext (fun b => S.mul_left hS a₁ a₂ b)

theorem toBiHom_apply (S : HilbertSymbol F E n) (hS : S.IsSourceHilbertSymbol) (a b : Fˣ) :
    (S.toBiHom hS a) b = S.toFun a b := rfl

theorem toBiHom_one_left (S : HilbertSymbol F E n) (hS : S.IsSourceHilbertSymbol) (b : Fˣ) : S.toFun 1 b = 1 := by
  rw [← toBiHom_apply S hS, map_one]; rfl

end LocalSymbol

end HilbertSymbol
