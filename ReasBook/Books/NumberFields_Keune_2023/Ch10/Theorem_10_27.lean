/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import NumberFields_Keune_2023.Ch10.Definition_10_18
public import Mathlib.NumberTheory.NumberField.Basic
public import NumberFields_Keune_2023.Ch10.Proposition_10_25

/-! # Theorem 10.12 · Keune, *Number Fields* -/

@[expose] public section

universe u

open IsDedekindDomain

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace FinitePlace

noncomputable def equivMaximalIdeal : FinitePlace K ≃ MaximalSpectrum (RingOfIntegers K) :=
  (equivHeightOneSpectrum).trans
    (HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField K))

/-- Normal form of `equivMaximalIdeal` on the forward side: the image of a finite place is the
maximal ideal underlying `FinitePlace.maximalIdeal`. -/
theorem equivMaximalIdeal_apply (w : FinitePlace K) :
    (equivMaximalIdeal w).asIdeal = w.maximalIdeal.asIdeal :=
  rfl

/-- Normal form of `equivMaximalIdeal` on the inverse side: the finite place attached to a maximal
ideal `𝔭` is `FinitePlace.mk` of the corresponding nonzero prime ideal. -/
theorem equivMaximalIdeal_symm_apply (𝔭 : MaximalSpectrum (RingOfIntegers K)) :
    equivMaximalIdeal.symm 𝔭 =
      mk ((HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField K)).symm 𝔭) :=
  rfl

/-- Round-trip index lemma: the prime ideal underlying the finite place assigned to `𝔭` is `𝔭`
itself, so `equivMaximalIdeal.symm` is a section of `FinitePlace.maximalIdeal`. -/
theorem equivMaximalIdeal_symm_asIdeal (𝔭 : MaximalSpectrum (RingOfIntegers K)) :
    (equivMaximalIdeal.symm 𝔭).maximalIdeal.asIdeal = 𝔭.asIdeal := by
  exact congrArg MaximalSpectrum.asIdeal (equivMaximalIdeal.apply_symm_apply 𝔭)

theorem bijective_maximalIdealSpectrum :
    Function.Bijective (fun 𝔭 : MaximalSpectrum (RingOfIntegers K) ↦ equivMaximalIdeal.symm 𝔭) := equivMaximalIdeal.symm.bijective

theorem mk_isEquiv_adicAbv_of_maximalIdeal (𝔭 : MaximalSpectrum (RingOfIntegers K))
    (𝔭' : HeightOneSpectrum (RingOfIntegers K))
    (h𝔭' : (HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField K)) 𝔭' = 𝔭) :
    (equivMaximalIdeal.symm 𝔭).val.IsEquiv
        (𝔭'.adicAbv (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭')) := by
  subst 𝔭
  have hh : (equivMaximalIdeal.symm
      ((HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField K)) 𝔭')).val =
      𝔭'.adicAbv (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭') := by
    ext x
    rw [equivMaximalIdeal_symm_apply, Equiv.symm_apply_apply]
    exact FinitePlace.norm_embedding 𝔭' x
  rw [hh]
  exact AbsoluteValue.IsEquiv.refl _

theorem equivMaximalIdeal_symm_apply_adicAbv (𝔭 : MaximalSpectrum (RingOfIntegers K))
    (𝔭' : HeightOneSpectrum (RingOfIntegers K))
    (h𝔭' : (HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField K)) 𝔭' = 𝔭)
    (x : K) :
    equivMaximalIdeal.symm 𝔭 x =
      𝔭'.adicAbv (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭') x := by
  subst 𝔭
  rw [equivMaximalIdeal_symm_apply, Equiv.symm_apply_apply, mk_apply]
  exact FinitePlace.norm_embedding 𝔭' x

theorem isNonarchimedean_equivMaximalIdeal_symm (𝔭 : MaximalSpectrum (RingOfIntegers K)) :
    (equivMaximalIdeal.symm 𝔭).val.IsNonarchimedean := by
  let P := (HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField K)).symm 𝔭
  have hP := (HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField K)).apply_symm_apply 𝔭
  have hx (x : K) := equivMaximalIdeal_symm_apply_adicAbv 𝔭 P hP x
  constructor
  · obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
    have hmap : algebraMap (RingOfIntegers K) K a ≠ 0 := by
      rw [← map_zero (algebraMap (RingOfIntegers K) K)]
      exact (IsFractionRing.injective (RingOfIntegers K) K).ne hne
    refine ⟨algebraMap _ K a, hmap, ?_⟩
    change equivMaximalIdeal.symm 𝔭 (algebraMap _ K a) ≠ 1
    rw [hx]
    exact ((P.adicAbv_coe_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal P) a).mpr ha).ne
  · intro z
    change equivMaximalIdeal.symm 𝔭 (z : K) ≤ 1
    rw [hx]
    exact HeightOneSpectrum.adicAbv_intCast_le_one K P z

end FinitePlace

end NumberField

end
