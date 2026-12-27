/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch3.Lemma_3_51_ResidueModule
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! # Lemma 3.29 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open Module
open scoped NumberField

namespace NumberField

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

private theorem residue_basis_det_not_dvd
    (α : Fin (Module.finrank ℚ K) → 𝓞 K)
    (hb : Basis (Fin (Module.finrank ℚ K)) (ZMod p) (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}))
    (hα : ∀ i, hb i = Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) (α i))
    (e : Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) :
    ¬ (p : ℤ) ∣ (e.toMatrix α).det := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)})
  let C := e.toMatrix α
  let A := (Int.castRingHom (ZMod p)).mapMatrix C
  let B := hb.toMatrix (q ∘ e)
  have hrep (j) : hb j = ∑ k, (C k j : ZMod p) • q (e k) := by
    rw [hα, ← e.sum_repr (α j), map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
    rfl
  have hBA : B * A = 1 := by
    ext i j
    have h := congrArg (fun v ↦ hb.repr v i) (hrep j)
    simpa only [B, A, Matrix.mul_apply, Module.Basis.toMatrix_apply, Function.comp_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, map_sum,
      Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self_apply, Matrix.one_apply, eq_comm, mul_comm] using h.symm
  have hn := Matrix.det_ne_zero_of_left_inverse hBA
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) C.det ≠ 0
  rwa [RingHom.map_det]

theorem dvd_discr_iff_dvd_discr_of_basis_mod_p
    (α : Fin (Module.finrank ℚ K) → 𝓞 K)
    (hb : Basis (Fin (Module.finrank ℚ K)) (ZMod p) (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}))
    (hα : ∀ i, hb i = Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) (α i)) :
    (p : ℤ) ∣ NumberField.discr K ↔ (p : ℤ) ∣ Algebra.discr ℤ α := by
  classical
  let e := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  have hn := residue_basis_det_not_dvd α hb hα e
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))
  have hpow := (hprime.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).not.mpr hn
  have hD := Algebra.discr_of_matrix_vecMul e (e.toMatrix α)
  rw [Basis.toMatrix_map_vecMul, NumberField.discr_eq_discr K e] at hD
  rw [hD, hprime.dvd_mul, or_iff_right hpow]

theorem linearIndependent_of_basis_mod_p
    (α : Fin (Module.finrank ℚ K) → 𝓞 K)
    (hb : Basis (Fin (Module.finrank ℚ K)) (ZMod p) (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}))
    (hα : ∀ i, hb i = Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) (α i)) :
    LinearIndependent ℚ fun i ↦ (α i : K) := by
  classical
  let e := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  have hn := residue_basis_det_not_dvd α hb hα e
  have hd : (e.toMatrix α).det ≠ 0 := fun h ↦ hn (h ▸ dvd_zero _)
  have hD := Algebra.discr_of_matrix_vecMul e (e.toMatrix α)
  rw [Basis.toMatrix_map_vecMul, NumberField.discr_eq_discr K e] at hD
  have hc : (Algebra.discr ℤ α : ℚ) = Algebra.discr ℚ (fun i ↦ (α i : K)) := by
    change algebraMap ℤ ℚ (Algebra.traceMatrix ℤ α).det = (Algebra.traceMatrix ℚ _).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (α i * α j)).symm
  by_contra h
  rw [Algebra.discr_zero_of_not_linearIndependent ℚ h] at hc
  have hzero : Algebra.discr ℤ α = 0 := by exact_mod_cast hc
  exact (mul_ne_zero (pow_ne_zero _ hd) (NumberField.discr_ne_zero K)) (hD.symm.trans hzero)

end NumberField
