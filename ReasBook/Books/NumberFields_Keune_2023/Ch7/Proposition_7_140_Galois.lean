/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

universe u v w x

namespace FractionalIdeal

variable (R : Type u) [CommRing R] [IsDomain R]
variable {S : Type v} [CommRing S] [IsDomain S] [Algebra R S]
variable {K : Type w} [Field K] [Algebra R K] [IsFractionRing R K]
variable {L : Type x} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
  [Algebra.IsAlgebraic K L]

noncomputable def galoisConj (σ : Gal(L/K)) (I : FractionalIdeal S⁰ L) : FractionalIdeal S⁰ L :=
  ringEquivOfRingEquiv L L (galRestrict R K L S σ) I

theorem galoisConj_def (σ : Gal(L/K)) (I : FractionalIdeal S⁰ L) :
    galoisConj R σ I = ringEquivOfRingEquiv L L (galRestrict R K L S σ) I := rfl

/-- The identity of the Galois group acts trivially on fractional ideals:
`galoisConj R 1 I = I`. -/
theorem galoisConj_one (I : FractionalIdeal S⁰ L) :
    galoisConj R (1 : Gal(L/K)) I = I := by
  rw [galoisConj, map_one]
  change ringEquivOfRingEquiv L L (RingEquiv.refl S) I = I
  rw [ringEquivOfRingEquiv_refl]
  rfl

/-- Composition law for `FractionalIdeal.galoisConj`: conjugation by `σ * τ` is conjugation by
`τ` followed by conjugation by `σ`, i.e. `galoisConj` is a left action of `Gal(L/K)` on the
fractional ideals of the integral closure. -/
theorem galoisConj_mul (σ τ : Gal(L/K)) (I : FractionalIdeal S⁰ L) :
    galoisConj R σ (galoisConj R τ I) = galoisConj R (σ * τ) I := by
  simp only [galoisConj, map_mul]
  exact (ringEquivOfRingEquiv_trans_apply L L L _ _ I).symm

set_option maxHeartbeats 800000 in

theorem galoisConj_coeIdeal (σ : Gal(L/K)) (J : Ideal S) :
    galoisConj R σ (J : FractionalIdeal S⁰ L) =
      (Ideal.map (galRestrict R K L S σ : S →+* S) J : FractionalIdeal S⁰ L) := by
  let e : S ≃+* S := (galRestrict R K L S σ).toRingEquiv
  change ringEquivOfRingEquiv L L e (J : FractionalIdeal S⁰ L) = _
  ext x
  rw [← mem_coe, ← val_eq_coe, ringEquivOfRingEquiv_apply_val, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_coeIdeal S⁰).1 hy
    exact (mem_coeIdeal S⁰).2 ⟨e z, Ideal.mem_map_of_mem _ hz, by
      simp⟩
  · intro hx
    obtain ⟨z, hz, rfl⟩ := (mem_coeIdeal S⁰).1 hx
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).1 hz
    exact ⟨algebraMap S L y, (mem_coeIdeal S⁰).2 ⟨y, hy, rfl⟩, by
      simp⟩

end FractionalIdeal
