/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Theorem_1_94
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # Lemma 1.47 · Keune, *Number Fields* -/

@[expose] public section

universe u uι

open Module
open scoped NumberField

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

theorem coe_discr_of_isIntegral {ι : Type uι} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    (Algebra.discr ℤ (fun i ↦ (⟨b i, hb i⟩ : 𝓞 K)) : ℚ) = Algebra.discr ℚ b := by
  let v : ι → 𝓞 K := fun i ↦ ⟨b i, hb i⟩
  change algebraMap ℤ ℚ (Algebra.traceMatrix ℤ v).det = (Algebra.traceMatrix ℚ b).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]
  exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (v i * v j)).symm

theorem sq_dvd_discr_of_isCoprime {n : ℕ} (b : Basis (Fin n) ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) (m : ℕ) (hm : m ≠ 0) (k : Fin n → ℤ)
    (hx : IsIntegral ℤ ((∑ i, (k i : K) * b i) / (m : K)))
    (hcop : IsCoprime (m : ℤ) ((Finset.univ : Finset (Fin n)).gcd k)) :
    (m : ℤ) ^ 2 ∣ Algebra.discr ℤ (fun i ↦ (⟨b i, hb i⟩ : 𝓞 K)) := by
  classical
  let v : Fin n → 𝓞 K := fun i ↦ ⟨b i, hb i⟩
  let N := Submodule.span ℤ (Set.range v)
  let t := N.toAddSubgroup.index
  let x : 𝓞 K := ⟨_, hx⟩
  let φ := (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
  have hmap : N.map φ = Submodule.span ℤ (Set.range b) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hmemb : (t • (x : K)) ∈ Submodule.span ℤ (Set.range b) := by
    rw [← hmap]
    exact ⟨t • x, N.toAddSubgroup.nsmul_index_mem x, map_nsmul φ t x⟩
  have hcoords := (b.mem_span_iff_repr_mem ℤ _).mp hmemb
  have hsum : (m : ℚ) • (x : K) = ∑ i, (k i : ℚ) • b i := by
    change (m : ℚ) • ((∑ i, (k i : K) * b i) / (m : K)) = _
    simp only [Algebra.smul_def, map_intCast, map_natCast]
    field_simp
  have hcoeff (i : Fin n) : (m : ℚ) * b.repr (x : K) i = k i := by
    have h := congrArg (fun y ↦ b.repr y i) hsum
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact h.trans (congrFun (b.repr_sum_self fun j ↦ (k j : ℚ)) i)
  have hdiv (i : Fin n) : (m : ℤ) ∣ (t : ℤ) * k i := by
    obtain ⟨c, hc⟩ := hcoords i
    refine ⟨c, ?_⟩
    change (c : ℚ) = b.repr (t • (x : K)) i at hc
    rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at hc
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← hcoeff i, hc]
    ring
  have hd : (m : ℤ) ∣ (t : ℤ) := by
    apply hcop.dvd_of_dvd_mul_right
    apply (Finset.gcd_mul_left' (s := Finset.univ) (f := k) (t : ℤ)).dvd_iff_dvd_right.mp
    exact Finset.dvd_gcd fun i _ ↦ hdiv i
  rw [discr_eq_index_sq_mul_discr b hb]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _

end NumberField
