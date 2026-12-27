/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.Data.ZMod.Basic

/-! # Lemma 16.52 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace IsCyclotomicExtension.Rat.Three

variable {K : Type u} [Field K] [CharZero K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

theorem existsUnique_congr_mod_nine_of_primary {α : 𝓞 K} (hα : (3 : 𝓞 K) ∣ α - 1) :
    ∃! jk : ZMod 3 × ZMod 3,
      (9 : 𝓞 K) ∣ α - (1 + 3 * hζ.toInteger) ^ jk.1.val * (-2 - 3 * hζ.toInteger) ^ jk.2.val := by
  classical
  let R := 𝓞 K
  let z : R := hζ.toInteger
  let P (u v : ZMod 3) : R := (1 + 3 * z) ^ u.val * (-2 - 3 * z) ^ v.val
  let L (u v : ZMod 3) : R := 1 - 3 * (v.val : R) + 3 * ((u.val : R) - (v.val : R)) * z
  have HL (u v : ZMod 3) : (9 : R) ∣ P u v - L u v := by
    first
    | exact pow_mul_congr_mod_nine hζ u v
    | have aux (x : R) (n : ℕ) : ∃ q : R, (1 + 3 * x) ^ n = 1 + 3 * (n : R) * x + 9 * q := by
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ih =>
          obtain ⟨q, hq⟩ := ih
          refine ⟨q + (n : R) * x ^ 2 + 3 * q * x, ?_⟩
          rw [pow_succ, hq, Nat.cast_succ]
          ring
      obtain ⟨p, hp⟩ := aux z u.val
      obtain ⟨q, hq⟩ := aux (-1 - z) v.val
      dsimp only [P, L]
      rw [show (-2 - 3 * z : R) = 1 + 3 * (-1 - z) by ring, hp, hq]
      refine ⟨p + q + (u.val : R) * z * (v.val : R) * (-1 - z) + 3 * ((u.val : R) * z * q + (v.val : R) * (-1 - z) * p) + 9 * p * q, ?_⟩
      ring
  let pb : PowerBasis ℤ R := hζ.integralPowerBasis
  have hgen : pb.gen = z := hζ.integralPowerBasis_gen
  have hdim : pb.dim = 2 := by
    have ht : pb.dim = Nat.totient 3 := hζ.integralPowerBasis_dim
    rw [ht]
    decide
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have e := congrArg Fin.val h
    simp [i0, i1] at e
  have B0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow]; simp [i0]
  have B1 : pb.basis i1 = z := by rw [pb.basis_eq_pow, hgen]; simp [i1]
  have C (a b : ℤ) : (9 : R) ∣ (a : R) + (b : R) * z ↔ (9 : ℤ) ∣ a ∧ (9 : ℤ) ∣ b := by
    constructor
    · rintro ⟨w, hw⟩
      have e : a • pb.basis i0 + b • pb.basis i1 = (9 : ℤ) • w := by
        simpa [B0, B1, zsmul_eq_mul] using hw
      have e0 := congrArg (fun x : R => pb.basis.repr x i0) e
      have e1 := congrArg (fun x : R => pb.basis.repr x i1) e
      refine ⟨⟨pb.basis.repr w i0, ?_⟩, ⟨pb.basis.repr w i1, ?_⟩⟩
      · simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, Ne.symm h01] at e0
        simpa [zsmul_eq_mul] using e0
      · simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h01] at e1
        simpa [zsmul_eq_mul] using e1
    · rintro ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
      refine ⟨(c : R) + (d : R) * z, ?_⟩
      dsimp only [R]
      push_cast
      ring
  obtain ⟨β, hβ⟩ := hα
  let a : ℤ := pb.basis.repr β i0
  let b : ℤ := pb.basis.repr β i1
  have he : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hi := i.isLt
    have hv : i.val = 0 ∨ i.val = 1 := by omega
    exact hv.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  have hcoord : β = (a : R) + (b : R) * z := by
    have H := pb.basis.sum_repr β
    rw [he, Finset.sum_insert (by simpa using h01), Finset.sum_singleton, B0, B1] at H
    simpa [a, b, zsmul_eq_mul] using H.symm
  have ha : α = 1 + 3 * ((a : R) + (b : R) * z) := by
    rw [← hcoord]
    linear_combination hβ
  have E (u v : ZMod 3) : (9 : R) ∣ α - P u v ↔ (9 : ℤ) ∣ 3 * (a + (v.val : ℤ)) ∧ (9 : ℤ) ∣ 3 * (b - (u.val : ℤ) + (v.val : ℤ)) := by
    have hd : (9 : R) ∣ α - P u v ↔ (9 : R) ∣ α - L u v := by
      constructor
      · intro h
        convert dvd_add h (HL u v) using 1
        ring
      · intro h
        convert dvd_sub h (HL u v) using 1
        ring
    rw [hd, ← C, ha]
    dsimp [L, R]
    push_cast
    ring_nf
  have H9 (t : ℤ) : (9 : ℤ) ∣ 3 * t ↔ (3 : ℤ) ∣ t := by
    constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, by omega⟩
  have D (t : ℤ) : (3 : ℤ) ∣ t ↔ (t : ZMod 3) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).symm
  let j : ZMod 3 := ((b - a : ℤ) : ZMod 3)
  let k : ZMod 3 := ((-a : ℤ) : ZMod 3)
  have F (u v : ZMod 3) : (9 : R) ∣ α - P u v ↔ u = j ∧ v = k := by
    rw [E, H9, H9, D, D]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    constructor
    · rintro ⟨hu, hv⟩
      refine ⟨?_, ?_⟩
      · change u = ((b - a : ℤ) : ZMod 3)
        push_cast
        linear_combination hu - hv
      · change v = ((-a : ℤ) : ZMod 3)
        push_cast
        linear_combination hu
    · rintro ⟨rfl, rfl⟩
      dsimp [j, k]
      push_cast
      constructor <;> ring
  refine ⟨(j, k), (F j k).2 ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨u, v⟩ huv
  obtain ⟨hu, hv⟩ := (F u v).1 huv
  exact Prod.ext hu hv

theorem pow_mul_congr_mod_nine (j k : ZMod 3) :
    (9 : 𝓞 K) ∣ (1 + 3 * hζ.toInteger) ^ j.val * (-2 - 3 * hζ.toInteger) ^ k.val -
      (1 - 3 * (k.val : 𝓞 K) + 3 * ((j.val : 𝓞 K) - (k.val : 𝓞 K)) * hζ.toInteger) := by
  let R := 𝓞 K
  let z : R := hζ.toInteger
  change (9 : R) ∣ (1 + 3 * z) ^ j.val * (-2 - 3 * z) ^ k.val - (1 - 3 * (k.val : R) + 3 * ((j.val : R) - (k.val : R)) * z)
  have aux (x : R) (n : ℕ) : ∃ q : R, (1 + 3 * x) ^ n = 1 + 3 * (n : R) * x + 9 * q := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q + (n : R) * x ^ 2 + 3 * q * x, ?_⟩
      rw [pow_succ, hq, Nat.cast_succ]
      ring
  obtain ⟨p, hp⟩ := aux z j.val
  obtain ⟨q, hq⟩ := aux (-1 - z) k.val
  rw [show (-2 - 3 * z : R) = 1 + 3 * (-1 - z) by ring, hp, hq]
  refine ⟨p + q + (j.val : R) * z * (k.val : R) * (-1 - z) + 3 * ((j.val : R) * z * q + (k.val : R) * (-1 - z) * p) + 9 * p * q, ?_⟩
  ring

theorem pow_mul_congr_mod_nine_iff (j k j' k' : ZMod 3) :
    (9 : 𝓞 K) ∣ (1 + 3 * hζ.toInteger) ^ j.val * (-2 - 3 * hζ.toInteger) ^ k.val -
        (1 + 3 * hζ.toInteger) ^ j'.val * (-2 - 3 * hζ.toInteger) ^ k'.val ↔
      j = j' ∧ k = k' := by
  classical
  let R := 𝓞 K
  let z : R := hζ.toInteger
  let P (u v : ZMod 3) : R := (1 + 3 * z) ^ u.val * (-2 - 3 * z) ^ v.val
  let L (u v : ZMod 3) : R := 1 - 3 * (v.val : R) + 3 * ((u.val : R) - (v.val : R)) * z
  change (9 : R) ∣ P j k - P j' k' ↔ j = j' ∧ k = k'
  have HL (u v : ZMod 3) : (9 : R) ∣ P u v - L u v := by
    exact pow_mul_congr_mod_nine hζ u v
  let pb : PowerBasis ℤ R := hζ.integralPowerBasis
  have hgen : pb.gen = z := hζ.integralPowerBasis_gen
  have hdim : pb.dim = 2 := by
    have ht : pb.dim = Nat.totient 3 := hζ.integralPowerBasis_dim
    rw [ht]
    decide
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have e := congrArg Fin.val h
    simp [i0, i1] at e
  have B0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow]; simp [i0]
  have B1 : pb.basis i1 = z := by rw [pb.basis_eq_pow, hgen]; simp [i1]
  have C (a b : ℤ) : (9 : R) ∣ (a : R) + (b : R) * z → (9 : ℤ) ∣ a ∧ (9 : ℤ) ∣ b := by
    rintro ⟨w, hw⟩
    have e : a • pb.basis i0 + b • pb.basis i1 = (9 : ℤ) • w := by
      simpa [B0, B1, zsmul_eq_mul] using hw
    have e0 := congrArg (fun x : R => pb.basis.repr x i0) e
    have e1 := congrArg (fun x : R => pb.basis.repr x i1) e
    refine ⟨⟨pb.basis.repr w i0, ?_⟩, ⟨pb.basis.repr w i1, ?_⟩⟩
    · simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, Ne.symm h01] at e0
      simpa [zsmul_eq_mul] using e0
    · simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, h01] at e1
      simpa [zsmul_eq_mul] using e1
  constructor
  · intro h
    have hL : (9 : R) ∣ L j k - L j' k' := by
      convert dvd_sub (dvd_add h (HL j' k')) (HL j k) using 1
      ring
    have hC : (9 : R) ∣ ((3 * ((k'.val : ℤ) - (k.val : ℤ)) : ℤ) : R) + ((3 * ((j.val : ℤ) - (k.val : ℤ) - (j'.val : ℤ) + (k'.val : ℤ)) : ℤ) : R) * z := by
      convert hL using 1
      dsimp [L, R]
      push_cast
      ring
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := C _ _ hC
    have hkv := ZMod.val_lt k
    have hkv' := ZMod.val_lt k'
    have hjv := ZMod.val_lt j
    have hjv' := ZMod.val_lt j'
    have ek : k.val = k'.val := by omega
    have ej : j.val = j'.val := by omega
    have V (u : ZMod 3) : (u.val : ZMod 3) = u := by
      exact ZMod.natCast_zmod_val u
    exact ⟨(V j).symm.trans ((congrArg (fun n : ℕ => (n : ZMod 3)) ej).trans (V j')), (V k).symm.trans ((congrArg (fun n : ℕ => (n : ZMod 3)) ek).trans (V k'))⟩
  · rintro ⟨rfl, rfl⟩
    simp

end IsCyclotomicExtension.Rat.Three
