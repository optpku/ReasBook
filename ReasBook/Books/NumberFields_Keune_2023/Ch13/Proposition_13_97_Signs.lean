/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

def signs (a : 𝓞 K) : InfinitePlace K → Prop := fun v =>
  ∀ hv : v.IsReal, 0 < v.embedding_of_isReal hv (a : K)

set_option maxHeartbeats 1300000 in
lemma congruent {a b : 𝓞 K} {x y : Kˣ} (hx : (x : K) = a) (hy : (y : K) = b)
    (hc : toPrincipalIdeal (𝓞 K) K y ∈ M.coprimeSubgroup)
    (he : Ideal.Quotient.mk M.finitePart a = Ideal.Quotient.mk M.finitePart b)
    (hs : signs a = signs b) : x / y ∈ M.oneModSubgroup := by
  constructor
  · intro p hp
    have hpow : M.finitePart ≤ p.asIdeal ^ M.finiteExponent p := by
      apply Ideal.dvd_iff_le.mp
      apply Associates.mk_le_mk_iff_dvd.mp
      rw [Associates.mk_pow]
      exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr M.finitePart_ne_bot)
        p.associates_irreducible).mpr le_rfl
    have hm : a-b ∈ p.asIdeal ^ M.finiteExponent p := hpow (Ideal.Quotient.eq.mp he)
    rw [← p.intValuation_le_pow_iff_mem] at hm
    have hval := valuation_toPrincipalIdeal p y
    rw [hc p hp, neg_zero, WithZero.exp_zero] at hval
    rw [Units.val_div_eq_div_val,div_sub_one y.ne_zero,map_div₀,hval,div_one,hx,hy]
    change p.valuation K (algebraMap (𝓞 K) K a - algebraMap (𝓞 K) K b) ≤ _
    rw [← map_sub,p.valuation_of_algebraMap]
    exact hm
  · intro v hv hr
    let f := v.embedding_of_isReal hr
    have hl : 0 < f (x:K) ↔ 0 < f (y:K) := by
      rw [hx,hy]
      exact ⟨fun h => (show signs b v from hs ▸ (show signs a v from fun h' => by
        exact h)) hr,
        fun h => (show signs a v from hs.symm ▸ (show signs b v from fun h' => by
          exact h)) hr⟩
    change 0 < f _
    rw [Units.val_div_eq_div_val,map_div₀]
    by_cases h : 0 < f (x:K)
    · exact div_pos h (hl.mp h)
    · exact div_pos_of_neg_of_neg
        (lt_of_le_of_ne (le_of_not_gt h) ((map_ne_zero f).mpr x.ne_zero))
        (lt_of_le_of_ne (le_of_not_gt (mt hl.mpr h)) ((map_ne_zero f).mpr y.ne_zero))

end NumberField.Modulus.NFRay
