/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import NumberFields_Keune_2023.Ch20.Proposition_20_19_Idele
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain
open NumberField.InfinitePlace

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

private theorem value_one_of_sub_one_le {p : HeightOneSpectrum (𝓞 K)} {n : ℕ} (hn : 0 < n)
    {x : p.adicCompletion K} (hx : Valued.v (x - 1) ≤ WithZero.exp (-(n : ℤ))) :
    Valued.v x = 1 := by
  have hbound : WithZero.exp (-(n : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hx' : Valued.v (x - 1) < Valued.v (1 : p.adicCompletion K) := by
    rw [Valuation.map_one]
    exact hx.trans_lt hbound
  simpa only [Valuation.map_one] using Valuation.map_eq_of_sub_lt _ hx'

noncomputable def rayIdeleSubgroup (𝔪 : Modulus K) : Subgroup (IdeleGroup K) where
  carrier := {x | (∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
        Valued.v ((x : AdeleRing (𝓞 K) K).2 p - 1) ≤
          WithZero.exp (-(𝔪.finiteExponent p : ℤ))) ∧
      (∀ p : HeightOneSpectrum (𝓞 K), 𝔪.finiteExponent p = 0 →
        Valued.v ((x : AdeleRing (𝓞 K) K).2 p) = 1) ∧
      (∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal,
        0 < Completion.extensionEmbeddingOfIsReal hv ((x : AdeleRing (𝓞 K) K).1 v))}
  mul_mem' := by
    rintro x y ⟨hx, hx0, hxinf⟩ ⟨hy, hy0, hyinf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      let xp := (x : AdeleRing (𝓞 K) K).2 p
      let yp := (y : AdeleRing (𝓞 K) K).2 p
      change Valued.v (xp * yp - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))
      have hxv : Valued.v xp = 1 := value_one_of_sub_one_le hp (hx p hp)
      rw [show xp * yp - 1 = xp * (yp - 1) + (xp - 1) by ring]
      apply (Valuation.map_add _ _ _).trans
      rw [Valuation.map_mul, hxv, one_mul]
      exact max_le (hy p hp) (hx p hp)
    · intro p hp
      change Valued.v ((x : AdeleRing (𝓞 K) K).2 p * (y : AdeleRing (𝓞 K) K).2 p) = 1
      rw [Valuation.map_mul, hx0 p hp, hy0 p hp, one_mul]
    · intro v hv hvR
      let e := Completion.extensionEmbeddingOfIsReal hvR
      change 0 < e ((x : AdeleRing (𝓞 K) K).1 v * (y : AdeleRing (𝓞 K) K).1 v)
      rw [map_mul]
      exact mul_pos (hxinf v hv hvR) (hyinf v hv hvR)
  one_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro p _
      change Valued.v ((1 : p.adicCompletion K) - 1) ≤ _
      rw [sub_self, Valuation.map_zero]
      exact zero_le
    · intro p _
      exact Valuation.map_one _
    · intro v _ hv
      change 0 < Completion.extensionEmbeddingOfIsReal hv (1 : v.Completion)
      simp
  inv_mem' := by
    rintro x ⟨hx, hx0, hxinf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      let xp := (x : AdeleRing (𝓞 K) K).2 p
      let ixp := (↑x⁻¹ : AdeleRing (𝓞 K) K).2 p
      have hprod : ixp * xp = 1 :=
        congrArg (fun z : AdeleRing (𝓞 K) K ↦ z.2 p) x.inv_val
      have hxv : Valued.v xp = 1 := value_one_of_sub_one_le hp (hx p hp)
      have hix : Valued.v ixp = 1 := by
        have h := congrArg (fun z : p.adicCompletion K ↦ Valued.v z) hprod
        rwa [Valuation.map_mul, hxv, mul_one, Valuation.map_one] at h
      change Valued.v (ixp - 1) ≤ _
      rw [show ixp - 1 = -(ixp * (xp - 1)) by rw [mul_sub, hprod]; ring,
        Valuation.map_neg, Valuation.map_mul, hix, one_mul]
      exact hx p hp
    · intro p hp
      let xp := (x : AdeleRing (𝓞 K) K).2 p
      let ixp := (↑x⁻¹ : AdeleRing (𝓞 K) K).2 p
      have hprod : ixp * xp = 1 :=
        congrArg (fun z : AdeleRing (𝓞 K) K ↦ z.2 p) x.inv_val
      have h := congrArg (fun z : p.adicCompletion K ↦ Valued.v z) hprod
      change Valued.v ixp = 1
      rwa [Valuation.map_mul, hx0 p hp, mul_one, Valuation.map_one] at h
    · intro v hv hvR
      let e := Completion.extensionEmbeddingOfIsReal hvR
      let xv := (x : AdeleRing (𝓞 K) K).1 v
      let ixv := (↑x⁻¹ : AdeleRing (𝓞 K) K).1 v
      have hprod : ixv * xv = 1 :=
        congrArg (fun z : AdeleRing (𝓞 K) K ↦ z.1 v) x.inv_val
      have hxp : 0 < e xv := hxinf v hv hvR
      have hp : 0 < e ixv * e xv := by rw [← map_mul, hprod, map_one]; exact zero_lt_one
      exact pos_of_mul_pos_left hp (le_of_lt hxp)

theorem mem_rayIdeleSubgroup_iff (𝔪 : Modulus K) {x : IdeleGroup K} :
    x ∈ 𝔪.rayIdeleSubgroup ↔
      (∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
        Valued.v ((x : AdeleRing (𝓞 K) K).2 p - 1) ≤
          WithZero.exp (-(𝔪.finiteExponent p : ℤ))) ∧
      (∀ p : HeightOneSpectrum (𝓞 K), 𝔪.finiteExponent p = 0 →
        Valued.v ((x : AdeleRing (𝓞 K) K).2 p) = 1) ∧
      (∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal,
        0 < Completion.extensionEmbeddingOfIsReal hv ((x : AdeleRing (𝓞 K) K).1 v)) := Iff.rfl

abbrev IdeleClassGroup (𝔪 : Modulus K) : Type u :=
  IdeleGroup K ⧸ (principalIdeleSubgroup K ⊔ 𝔪.rayIdeleSubgroup)

def IdeleClassGroup.mk (𝔪 : Modulus K) : IdeleGroup K →* 𝔪.IdeleClassGroup :=
  QuotientGroup.mk' (principalIdeleSubgroup K ⊔ 𝔪.rayIdeleSubgroup)

end Modulus

end NumberField
