/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

import Mathlib.Tactic.Group
public import NumberFields_Keune_2023.Ch18.Remark_18_108
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public noncomputable section

open scoped NumberField
open IsDedekindDomain

universe u

namespace NumberField

structure ArtinPrimeData (K L : Type u) [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] where
  above : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 L)
  liesOver : ∀ p, (above p).asIdeal.LiesOver p.asIdeal
  frobenius : HeightOneSpectrum (𝓞 K) → Gal(L/K)
  frobenius_spec : ∀ p (x : 𝓞 L),
    frobenius p • x - x ^ Ideal.absNorm p.asIdeal ∈ (above p).asIdeal

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev artinInertiaFixed (D : ArtinPrimeData K L)
    (ρ : Representation ℂ Gal(L/K) V) (p : HeightOneSpectrum (𝓞 K)) : Submodule ℂ V :=
  Representation.invariants (ρ.comp ((D.above p).asIdeal.inertia Gal(L/K)).subtype)

theorem artinFrobenius_preserves_inertiaFixed (D : ArtinPrimeData K L)
    (ρ : Representation ℂ Gal(L/K) V) (p : HeightOneSpectrum (𝓞 K)) :
    ∀ x ∈ artinInertiaFixed D ρ p, ρ (D.frobenius p) x ∈ artinInertiaFixed D ρ p := by
  intro x hx
  let q := (D.above p).asIdeal
  let σ := D.frobenius p
  have hσ (y : 𝓞 L) : σ • y ∈ q ↔ y ∈ q := by
    have hp : Ideal.absNorm p.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr p.ne_bot
    have hh : σ • y - y ^ Ideal.absNorm p.asIdeal ∈ q := D.frobenius_spec p y
    constructor
    · intro h
      have hy : y ^ Ideal.absNorm p.asIdeal ∈ q := by
        convert q.sub_mem h hh using 1
        ring
      exact (D.above p).isPrime.mem_of_pow_mem _ hy
    · intro h
      convert q.add_mem hh (q.pow_mem_of_mem h _ (Nat.pos_of_ne_zero hp)) using 1
      ring
  intro ⟨g,hg⟩
  let t : Gal(L/K) := σ⁻¹ * g * σ
  have ht : t ∈ q.inertia Gal(L/K) := by
    intro y
    apply (hσ _).mp
    rw [smul_sub]
    change σ • ((σ⁻¹ * g * σ) • y) - σ • y ∈ q
    rw [← mul_smul, show σ * (σ⁻¹ * g * σ) = g * σ by group, mul_smul]
    exact hg (σ • y)
  change ρ g (ρ σ x) = ρ σ x
  have hxt : ρ t x = x := hx ⟨t,ht⟩
  calc
    ρ g (ρ σ x) = ρ (g * σ) x := by rw [map_mul]; rfl
    _ = ρ (σ * t) x := by congr 1; dsimp [t]; group
    _ = ρ σ (ρ t x) := by rw [map_mul]; rfl
    _ = ρ σ x := by rw [hxt]

def artinRepresentationL (D : ArtinPrimeData K L) (ρ : Representation ℂ Gal(L/K) V)
    (s : ℂ) : ℂ :=
  ∏' p : HeightOneSpectrum (𝓞 K),
    artinDetLocalFactor
      ((ρ (D.frobenius p)).restrict (artinFrobenius_preserves_inertiaFixed D ρ p))
      (Ideal.absNorm p.asIdeal) s

end NumberField
