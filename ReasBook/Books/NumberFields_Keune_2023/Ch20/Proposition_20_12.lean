/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Lemma_20_8
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

/-- The diagonally embedded number field is discrete in its adèle ring. -/
theorem discreteTopology_principalAdeleSubgroup :
    DiscreteTopology (AdeleRing.principalSubgroup (𝓞 K) K) := by
  classical
  let A := AdeleRing (𝓞 K) K
  let D := AdeleRing.principalSubgroup (𝓞 K) K
  let U : Set A := {x | ∀ v : InfinitePlace K, ‖x.1 v‖ < 1}
  have hU : IsOpen U := by
    change IsOpen {x : A | ∀ v : InfinitePlace K, ‖x.1 v‖ < 1}
    rw [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro v
    exact isOpen_lt ((continuous_apply v).comp continuous_fst).norm continuous_const
  have hopen := hU.inter (isOpen_SAdeleRingBase K ∅)
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  convert! hopen.preimage (continuous_subtype_val (p := fun x : A => x ∈ D)) using 1
  ext x
  constructor
  · rintro (rfl : x = 0)
    exact ⟨fun v => by change ‖(0 : v.Completion)‖ < 1; simp, (SAdeleRingBase K ∅).zero_mem⟩
  · rintro ⟨hb, hf⟩
    obtain ⟨k,hk⟩ := x.property
    have hfin (q : HeightOneSpectrum (𝓞 K)) : q.valuation K k ≤ 1 := by
      have := (mem_SAdeleRingBase_iff K ∅).mp hf q (by simp)
      change Valued.v ((x.val : A).2 q) ≤ (1 : WithZero (Multiplicative ℤ)) at this
      rw [← hk] at this
      exact (q.valuedAdicCompletion_eq_valuation' k) ▸ this
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K k hfin
    have harch (v : InfinitePlace K) : v (a : K) < 1 := by
      have h := hb v
      change ‖(x.val : A).1 v‖ < 1 at h
      rw [← hk, ← ha] at h
      exact (InfinitePlace.Completion.norm_coe v ((WithAbs.equiv v.1).symm (a : K))) ▸ h
    have ha0 : a = 0 := by
      by_contra hn
      let v : InfinitePlace K := Classical.arbitrary _
      exact (harch v).not_ge (InfinitePlace.one_le_of_lt_one (w := v) hn (fun w _ => harch w))
    have hk0 : k = 0 := by simpa [ha0] using ha.symm
    change x = 0
    apply Subtype.ext
    simpa [hk0] using hk.symm

end NumberField
