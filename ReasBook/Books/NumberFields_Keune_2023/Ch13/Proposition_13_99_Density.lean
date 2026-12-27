/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_99_Average

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFDensity
open Filter Topology
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma result (X : Subgroup (DirichletChar K M)) [Finite X] :
    ∃ δ : ℝ, HasDirichletDensity K (trivialPrimes X) δ ∧ δ ≤ (Nat.card X : ℝ)⁻¹ := by
  letI : Fintype X := Fintype.ofFinite X
  choose a ha ht using fun χ : X => limit_one M χ.val
  have hs : ∑ χ : X, a χ ≤ 1 := by
    calc
      _ ≤ ∑ χ : X, if χ = 1 then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro χ _
        by_cases h : χ = 1
        · simpa [h] using ha χ
        · have h' : χ.val ≠ 1 := fun e => h (Subtype.ext e)
          simpa [h,h'] using ha χ
      _ = _ := by simp
  let w := (Nat.card X : ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr Nat.card_pos
  let δ := (∑ χ : X,a χ)/w
  refine ⟨δ,?_,by simpa [δ,w] using div_le_div_of_nonneg_right hs hw.le⟩
  have hl : Tendsto (fun s => primeDirichletSeries K (trivialPrimes X) s / D s)
      (𝓝[>] (1:ℝ)) (𝓝 δ) := by
    have hu : Tendsto (fun s => ∑ χ : X,(primes M χ.val s).re / D s)
        (𝓝[>] (1:ℝ)) (𝓝 (∑ χ : X,a χ)) :=
      tendsto_finsetSum _ fun χ _ => ht χ
    refine (hu.div_const w).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← Finset.sum_div,sum_primes M X s hs]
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
