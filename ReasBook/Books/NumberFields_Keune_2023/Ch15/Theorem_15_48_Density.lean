/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_48_Shift
public import NumberFields_Keune_2023.Ch15.Theorem_15_48_FiniteChange

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain Filter Topology
namespace NumberField.Modulus.NFDensity
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

set_option maxHeartbeats 1800000 in
lemma principal_limit :
    Tendsto (fun s => (primes M 1 s).re / D s) (𝓝[>] 1) (𝓝 1) := by
  let X := (⊥ : Subgroup (DirichletChar K M))
  have hd : HasDirichletDensity K (trivialPrimes X) 1 := by
    refine away M (hasDirichletDensity_maximalIdeals K) (fun _ h => h) (fun _ h => h.1) ?_
    intro p hp hn
    refine iff_of_true hp ?_
    refine ⟨hp,fun χ hχ => ⟨⟨_,outside M p hp hn⟩,rfl,?_⟩⟩
    obtain rfl : χ = 1 := hχ
    rfl
  letI : Unique X := inferInstanceAs (Unique ↥(⊥ : Subgroup (DirichletChar K M)))
  refine (NFBound.normalized hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h := sum_primes M X s hs
  rw [Fintype.sum_unique,Nat.card_unique,Nat.cast_one,one_mul] at h
  have hu : (default : X).val = 1 := (default : X).property
  rw [hu] at h
  exact congrArg (· / D s) h.symm

variable (X : Subgroup (DirichletChar K M)) [Fintype X] (C : M.RayClassGroup)

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma shifted_density :
    HasDirichletDensity K (shifted M X C) (1 / (Nat.card X : ℝ)) := by
  letI : Finite M.RayClassGroup := NFRay.finite_ray M
  letI : Finite X := Fintype.finite (inferInstance : Fintype X)
  let w := (Nat.card X : ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr Nat.card_pos
  have hl : Tendsto (fun s => primeDirichletSeries K (shifted M X C) s / D s)
      (𝓝[>] (1:ℝ)) (𝓝 (1/w)) := by
    have hu : Tendsto (fun s => ∑ χ : X,((χ.val C : ℂ)⁻¹ * primes M χ.val s).re / D s)
        (𝓝[>] (1:ℝ)) (𝓝 (∑ χ : X, if χ = 1 then (1:ℝ) else 0)) := by
      apply tendsto_finsetSum
      intro χ _
      by_cases h : χ = 1
      · simpa [h] using principal_limit M
      have hn : χ.val ≠ 1 := fun he => h (Subtype.ext he)
      have ht := (nontrivial_prime_limit M hn).const_mul (χ.val C : ℂ)⁻¹
      have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
      simpa only [if_neg h,Function.comp_def,← mul_div_assoc,Complex.div_ofReal_re,
        mul_zero,Complex.zero_re] using hr
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at hu
    refine (hu.div_const w).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← Finset.sum_div,shifted_sum M X C s hs]
    change w * _ / _ / w = _
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hw.ne']
  have hd : Tendsto (fun s => primeDirichletSeries K {p : Ideal (𝓞 K) | p.IsMaximal} s / D s)
      (𝓝[>] (1:ℝ)) (𝓝 1) := tendsto_primeDirichletSeries_maximal_div_neg_log K
  have he := hl.div hd one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  have hd' : Tendsto D (𝓝[>] 1) atTop := tendsto_neg_log_sub_one_nhdsGT_one_atTop
  filter_upwards [hd'.eventually (eventually_gt_atTop (0:ℝ))] with s hs
  exact div_div_div_cancel_right₀ hs.ne' _ _

end NumberField.Modulus.NFDensity
