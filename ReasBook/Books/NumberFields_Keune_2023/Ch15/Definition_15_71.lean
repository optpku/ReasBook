/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_66
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField.Modulus

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

private theorem valuation_eq_one_of_sub_lt_one
    {F : Type u} [Field F] (w : Valuation F ℤᵐ⁰) {x : F}
    (hx : w (x - 1) < 1) : w x = 1 := by
  apply le_antisymm
  · calc
      w x = w ((x - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ max (w (x - 1)) (w 1) := w.map_add _ _
      _ ≤ 1 := max_le hx.le (by simp)
  · by_contra! h
    have ht := w.map_add x (-(x - 1))
    rw [show x + -(x - 1) = 1 by ring, map_one, w.map_neg] at ht
    exact (not_lt_of_ge ht) (max_lt h hx)

private theorem exp_neg_lt_one (t : ℕ) (ht : 0 < t) :
    WithZero.exp (-(t : ℤ)) < (1 : ℤᵐ⁰) := by
  change WithZero.exp (-(t : ℤ)) < WithZero.exp (0 : ℤ)
  rw [WithZero.exp_lt_exp]
  omega

def localRayUnits (p : HeightOneSpectrum (𝓞 K)) (t : ℕ) : Subgroup (p.adicCompletion K)ˣ where
  carrier := {a | if t = 0 then Valued.v (a : p.adicCompletion K) = 1
    else Valued.v ((a : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))}
  one_mem' := by
    change if t = 0 then Valued.v (1 : p.adicCompletion K) = 1
      else Valued.v ((1 : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))
    split <;> simp
  mul_mem' := by
    intro a b ha hb
    change (if t = 0 then Valued.v (a : p.adicCompletion K) = 1
      else Valued.v ((a : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))) at ha
    change (if t = 0 then Valued.v (b : p.adicCompletion K) = 1
      else Valued.v ((b : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))) at hb
    change if t = 0 then Valued.v ((a * b : (p.adicCompletion K)ˣ) : p.adicCompletion K) = 1
      else Valued.v (((a * b : (p.adicCompletion K)ˣ) : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))
    by_cases ht : t = 0
    · simp only [ht, if_true] at ha hb ⊢
      rw [Units.val_mul, map_mul, ha, hb, one_mul]
    · simp only [ht, if_false] at ha hb ⊢
      let w : Valuation (p.adicCompletion K) ℤᵐ⁰ := Valued.v
      have wa := valuation_eq_one_of_sub_lt_one w
        (lt_of_le_of_lt ha (exp_neg_lt_one t (Nat.pos_of_ne_zero ht)))
      rw [Units.val_mul, show (a : p.adicCompletion K) * (b : p.adicCompletion K) - 1 =
        ((a : p.adicCompletion K) - 1) + (a : p.adicCompletion K) * ((b : p.adicCompletion K) - 1) by ring]
      apply le_trans (w.map_add _ _)
      apply max_le ha
      rw [map_mul, wa, one_mul]
      exact hb
  inv_mem' := by
    intro a ha
    change (if t = 0 then Valued.v (a : p.adicCompletion K) = 1
      else Valued.v ((a : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))) at ha
    change if t = 0 then Valued.v ((a⁻¹ : (p.adicCompletion K)ˣ) : p.adicCompletion K) = 1
      else Valued.v (((a⁻¹ : (p.adicCompletion K)ˣ) : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))
    by_cases ht : t = 0
    · simp only [ht, if_true] at ha ⊢
      rw [Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one]
    · simp only [ht, if_false] at ha ⊢
      let w : Valuation (p.adicCompletion K) ℤᵐ⁰ := Valued.v
      have wa := valuation_eq_one_of_sub_lt_one w
        (lt_of_le_of_lt ha (exp_neg_lt_one t (Nat.pos_of_ne_zero ht)))
      have hid : (a : p.adicCompletion K)⁻¹ - 1 =
          -((a : p.adicCompletion K) - 1) * (a : p.adicCompletion K)⁻¹ := by
        rw [neg_mul, sub_mul, mul_inv_cancel₀ a.ne_zero, one_mul]
        ring
      rw [Units.val_inv_eq_inv_val, hid]
      change w (-((a : p.adicCompletion K) - 1) * (a : p.adicCompletion K)⁻¹) ≤ _
      rw [map_mul, w.map_neg, map_inv₀, wa, inv_one, mul_one]
      exact ha

theorem mem_localRayUnits_iff_of_pos (p : HeightOneSpectrum (𝓞 K)) {t : ℕ} (ht : 0 < t)
    (a : (p.adicCompletion K)ˣ) :
    a ∈ localRayUnits p t ↔ Valued.v ((a : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ)) := by
  change (if t = 0 then Valued.v (a : p.adicCompletion K) = 1
    else Valued.v ((a : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))) ↔ _
  rw [if_neg ht.ne']

def infiniteRayUnits (v : InfinitePlace K) : Subgroup v.Completionˣ where
  carrier := {a | ∀ hv : v.IsReal,
    0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (a : v.Completion)}
  one_mem' := by
    intro hv
    simp
  mul_mem' := by
    intro a b ha hb hv
    rw [Units.val_mul, map_mul]
    exact mul_pos (ha hv) (hb hv)
  inv_mem' := by
    intro a ha hv
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_pos.mpr (ha hv)

def IsFiniteArtinAt (p : HeightOneSpectrum (𝓞 K))
    (θ : (p.adicCompletion K)ˣ →* (L ≃ₐ[K] L)) : Prop :=
  ∃ (n : Modulus K) (P : PrimePowerCofactor n p)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L)),
    n.IsArtinMapFor L φ ∧ localRayUnits p P.t ≤ θ.ker ∧
      ∀ a : P.fullCofactor.oneModSubgroup,
        θ (Units.map (algebraMap K (p.adicCompletion K)) a.val) =
          shiftedArtin P.fullCofactor (some p) φ a

def IsInfiniteArtinAt (v : InfinitePlace K) (θ : v.Completionˣ →* (L ≃ₐ[K] L)) : Prop :=
  ∃ (n : Modulus K) (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L)),
    v ∈ n.infinitePart ∧ n.IsArtinMapFor L φ ∧ infiniteRayUnits v ≤ θ.ker ∧
      ∀ a : (n.removeInfinitePlace v).oneModSubgroup,
        θ (Units.map (algebraMap K v.Completion) a.val) =
          shiftedArtin (n.removeInfinitePlace v) none φ a

end NumberField.Modulus
