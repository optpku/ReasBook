/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import NumberFields_Keune_2023.Ch1.Exercise_1_129_QuadraticField
public import NumberFields_Keune_2023.Ch9.Lemma_9_6_Ramification

/-! # Lemma 9.6 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Polynomial

universe u

namespace NumberField

lemma quadratic_disc_witness (K : Type u) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (h : CountNotUnramifiedIn K) :
    ∃ δ : K, δ ^ 2 = (discr K : K) ∧
      (discr K = 8 ∨ discr K = -4 ∨ discr K = -8) := by
  obtain ⟨σ,b,hs,hd⟩ := NFQuad.disc_det K
  let δ := (b 0:K) * σ (b 1:K) - (b 1:K) * σ (b 0:K)
  have ha : σ δ = -δ := by
    have hh (x : K) : σ (σ x) = x := by
      change (σ * σ) x = x
      rw [hs]; rfl
    dsimp only [δ]
    rw [map_sub,map_mul,map_mul,hh,hh]
    ring
  refine ⟨δ, hd, NFQuad.possibilities K h (NFQuad.not16 K σ b δ rfl ha hd) ?_⟩
  intro he
  have hz : δ^2 = (2:K)^2 := by
    change δ^2 = (discr K : K) at hd
    rw [hd,he]
    norm_num
  have htwo : σ (2:K) = 2 := by simpa only [Nat.cast_ofNat] using map_natCast σ 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with e|e <;>
    rw [e] at ha <;> norm_num [htwo] at ha

theorem iso_quadraticField_of_countNotUnramifiedIn (K : Type u) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (h : CountNotUnramifiedIn K) :
    Nonempty (K ≃ₐ[ℚ] QuadraticField 2) ∨ Nonempty (K ≃ₐ[ℚ] QuadraticField (-1)) ∨
      Nonempty (K ≃ₐ[ℚ] QuadraticField (-2)) :=
  by
    obtain ⟨δ,hd,hv⟩ := quadratic_disc_witness K h

    rcases hv with he|he|he <;> rw [he] at hd
    · left
      apply NFQuad.iso_of_sqrt K 2 (by rw [← Int.squarefree_natAbs, show (2:ℤ).natAbs = 2 by decide]; exact Nat.prime_two.squarefree) (by decide) (δ / 2)
      rw [div_pow,hd]
      norm_num
    · right; left
      apply NFQuad.iso_of_sqrt K (-1) (by rw [← Int.squarefree_natAbs, show ((-1):ℤ).natAbs = 1 by decide]; exact squarefree_one) (by decide) (δ / 2)
      rw [div_pow,hd]
      norm_num
    · right; right
      apply NFQuad.iso_of_sqrt K (-2) (by rw [← Int.squarefree_natAbs, show ((-2):ℤ).natAbs = 2 by decide]; exact Nat.prime_two.squarefree) (by decide) (δ / 2)
      rw [div_pow,hd]
      norm_num

theorem discr_mem_of_countNotUnramifiedIn (K : Type u) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (h : CountNotUnramifiedIn K) :
    NumberField.discr K = 8 ∨ NumberField.discr K = -4 ∨ NumberField.discr K = -8 :=
  by
    obtain ⟨_,_,hv⟩ := quadratic_disc_witness K h
    exact hv

theorem discr_eq_eight_of_countNotUnramifiedIn (K : Type u) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (h : CountNotUnramifiedIn K)
    (hreal : IsTotallyReal K) :
    NumberField.discr K = 8 :=
  by
    have := (NFQuad.real_iff K).mp hreal
    rcases discr_mem_of_countNotUnramifiedIn K h with he|he|he <;> omega

theorem discr_eq_neg_four_of_countNotUnramifiedIn (K : Type u) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (h : CountNotUnramifiedIn K)
    (hnreal : ¬ IsTotallyReal K) (hn8 : NumberField.discr K ≠ -8) :
    NumberField.discr K = -4 :=
  by
    have := mt (NFQuad.real_iff K).mpr hnreal
    rcases discr_mem_of_countNotUnramifiedIn K h with he|he|he <;> omega

theorem discr_eq_neg_eight_of_countNotUnramifiedIn (K : Type u) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (h : CountNotUnramifiedIn K)
    (h8 : NumberField.discr K ≠ 8) (h4 : NumberField.discr K ≠ -4) :
    NumberField.discr K = -8 :=
  by
    rcases discr_mem_of_countNotUnramifiedIn K h with he|he|he <;> omega

end NumberField

namespace ConductorDiscriminant

theorem conductorDiscriminant_eq_iff (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]
    [Fact (Irreducible (X ^ 2 - C (m : ℚ)))] :
    NumberField.CountNotUnramifiedIn (QuadraticField m) →
    conductorDiscriminant m = 8 ∨ conductorDiscriminant m = -4 ∨ conductorDiscriminant m = -8 :=
  by
    intro h
    exact NumberField.discr_mem_of_countNotUnramifiedIn (QuadraticField m) h

end ConductorDiscriminant
