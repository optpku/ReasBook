/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

def oneModSubgroup (𝔪 : Modulus K) : Subgroup Kˣ where
  carrier := {α | (∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
        p.valuation K ((α : K) - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))) ∧
      (∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (α : K))}
  mul_mem' := by
    intro a b ha hb
    constructor
    · intro p hp
      let w := p.valuation K
      have ha' := ha.1 p hp
      have hb' := hb.1 p hp
      have he : WithZero.exp (-(𝔪.finiteExponent p : ℤ)) < 1 := by
        change WithZero.exp (-(𝔪.finiteExponent p : ℤ)) < WithZero.exp (0 : ℤ)
        rw [WithZero.exp_lt_exp]
        omega
      have hlt : w ((a : K) - 1) < 1 := lt_of_le_of_lt ha' he
      have wa : w (a : K) = 1 := by
        apply le_antisymm
        · calc
            w (a : K) = w (((a : K) - 1) + 1) := by rw [sub_add_cancel]
            _ ≤ max (w ((a : K) - 1)) (w 1) := w.map_add _ _
            _ ≤ 1 := max_le hlt.le (by simp)
        · by_contra! h
          have ht := w.map_add (a : K) (-((a : K) - 1))
          rw [show (a : K) + -((a : K) - 1) = 1 by ring, map_one, w.map_neg] at ht
          exact (not_lt_of_ge ht) (max_lt h hlt)
      rw [Units.val_mul, show (a : K) * (b : K) - 1 = ((a : K) - 1) + (a : K) * ((b : K) - 1) by ring]
      apply le_trans (w.map_add _ _)
      apply max_le ha'
      rw [map_mul, wa, one_mul]
      exact hb'
    · intro v hv hreal
      rw [Units.val_mul, map_mul]
      exact mul_pos (ha.2 v hv hreal) (hb.2 v hv hreal)
  one_mem' := by
    constructor
    · intro p hp
      simp
    · intro v hv hreal
      simp
  inv_mem' := by
    intro a ha
    constructor
    · intro p hp
      let w := p.valuation K
      have ha' := ha.1 p hp
      have he : WithZero.exp (-(𝔪.finiteExponent p : ℤ)) < 1 := by
        change WithZero.exp (-(𝔪.finiteExponent p : ℤ)) < WithZero.exp (0 : ℤ)
        rw [WithZero.exp_lt_exp]
        omega
      have hlt : w ((a : K) - 1) < 1 := lt_of_le_of_lt ha' he
      have wa : w (a : K) = 1 := by
        apply le_antisymm
        · calc
            w (a : K) = w (((a : K) - 1) + 1) := by rw [sub_add_cancel]
            _ ≤ max (w ((a : K) - 1)) (w 1) := w.map_add _ _
            _ ≤ 1 := max_le hlt.le (by simp)
        · by_contra! h
          have ht := w.map_add (a : K) (-((a : K) - 1))
          rw [show (a : K) + -((a : K) - 1) = 1 by ring, map_one, w.map_neg] at ht
          exact (not_lt_of_ge ht) (max_lt h hlt)
      have hid : (a : K)⁻¹ - 1 = -((a : K) - 1) * (a : K)⁻¹ := by
        rw [neg_mul, sub_mul, mul_inv_cancel₀ a.ne_zero, one_mul]
        ring
      rw [Units.val_inv_eq_inv_val, hid]
      change w (-((a : K) - 1) * (a : K)⁻¹) ≤ _
      rw [map_mul, w.map_neg, map_inv₀, wa, inv_one, mul_one]
      exact ha'
    · intro v hv hreal
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.mpr (ha.2 v hv hreal)

def coprimeSubgroup (𝔪 : Modulus K) : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {I | ∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
      FractionalIdeal.count K p (I : FractionalIdeal (𝓞 K)⁰ K) = 0}
  mul_mem' := by
    intro I J hI hJ p hp
    rw [Units.val_mul, FractionalIdeal.count_mul K p I.isUnit.ne_zero J.isUnit.ne_zero,
      hI p hp, hJ p hp, add_zero]
  one_mem' := by
    intro p hp
    rw [Units.val_one]
    exact FractionalIdeal.count_one K p
  inv_mem' := by
    intro I hI p hp
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv K p, hI p hp, neg_zero]

def raySubgroup (𝔪 : Modulus K) : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  𝔪.oneModSubgroup.map (toPrincipalIdeal (𝓞 K) K)

abbrev RayClassGroup (𝔪 : Modulus K) : Type u :=
  ↥(𝔪.coprimeSubgroup) ⧸ (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup)

def RayClassGroup.mk (𝔪 : Modulus K) : 𝔪.coprimeSubgroup →* 𝔪.RayClassGroup :=
  QuotientGroup.mk' (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup)

theorem RayClassGroup.mk_surjective (𝔪 : Modulus K) :
    Function.Surjective (RayClassGroup.mk 𝔪) :=
  QuotientGroup.mk'_surjective _

end Modulus

end NumberField
