/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_2_MaxLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_6_1_Independence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `Theorem 8.6.3`: the expected maximum load in a balls-and-bins experiment

Source statement (chosen-balls numbering `Theorem 8.27`, label `Theorem 8.6.3`): in a
balls-and-bins experiment with `n = |I|` balls and `m = |S|` bins, suppose the coordinate
family `{X i}_{i ∈ I}` is pairwise independent and each `X i` is uniformly distributed over `S`.
Then

`E[M] ≤ Real.sqrt (n^2 / m + n)`, where `n = |I|`, `m = |S|` and `M = max {N s : s ∈ S}`.

Everything is stated with the reusable owners of `Definition 8.6.1`, `Definition 8.6.2` and
`Theorem 8.6.1`: `Setup.bin` for `N s`, `Setup.maxBin` for `M`, `Setup.IsUniform` for the
uniformity of each `X i`, and `Setup.IsPairwiseIndependent` for pairwise independence. The
expectation `E[M]` is the Bochner integral `∫ ω, (M ω : ℝ) ∂P`.
-/

open MeasureTheory

noncomputable section

public section

universe u

namespace BallsAndBins

variable {Ω : Type u} [MeasurableSpace Ω]

namespace Setup

/-- `Theorem 8.6.3`. Suppose the balls `{X i}_{i ∈ I}` are pairwise independent and each `X i` is
uniformly distributed over the `m` bins. Then the expected maximum load `M = max {N s : s ∈ S}`
satisfies `E[M] ≤ Real.sqrt (n^2 / m + n)`, where `n = |I|`, `m = |S|`, and
`E[M] = ∫ ω, (M ω : ℝ) ∂P`. -/
theorem expectedMaxBin_le_sqrt (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hPair : B.IsPairwiseIndependent) [MeasurableSingletonClass B.S] :
    (∫ ω, (B.maxBin ω : ℝ) ∂B.P) ≤
      Real.sqrt ((Fintype.card B.I : ℝ) ^ 2 / (Fintype.card B.S : ℝ) + (Fintype.card B.I : ℝ)) :=
  by
    classical
    letI : IsProbabilityMeasure B.P := B.isProbabilityMeasure
    let N : Ω → ℝ := fun w => B.maxBin w
    let D (i j : B.I) : Set Ω := {w | B.X i w = B.X j w}
    let v (i j : B.I) : Ω → ℝ := (D i j).indicator (fun _ => 1)
    let C (w : Ω) : ℝ := ∑ i, ∑ j, v i j w
    have hcount (w : Ω) : B.maxBin w ≤ Fintype.card B.I := by
      unfold Setup.maxBin
      apply Finset.sup_le
      intro k hk
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
      unfold Setup.bin
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hreal (w : Ω) : N w ≤ (Fintype.card B.I : ℝ) := by
      change (B.maxBin w : ℝ) ≤ _
      exact_mod_cast hcount w
    have hmeasN : Measurable N := by
      let f (z : B.I → B.S) : ℝ :=
        (((Finset.univ : Finset B.S).image (fun s => ((Finset.univ : Finset B.I).filter (fun i => z i = s)).card)).sup id : ℕ)
      have hf : Measurable f := measurable_of_finite _
      have hz : Measurable (fun w i => B.X i w) := measurable_pi_lambda _ hmeas
      exact hf.comp hz
    have hN : Integrable N B.P := by
      apply Integrable.of_bound hmeasN.aestronglyMeasurable (Fintype.card B.I : ℝ)
      apply Filter.Eventually.of_forall
      intro w
      rw [Real.norm_of_nonneg (by positivity)]
      exact hreal w
    have hN2 : Integrable (fun w => N w ^ 2) B.P := by
      apply Integrable.of_bound (hmeasN.pow_const 2).aestronglyMeasurable ((Fintype.card B.I : ℝ) ^ 2)
      apply Filter.Eventually.of_forall
      intro w
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (by positivity) (hreal w) _
    have hD (i j : B.I) : MeasurableSet (D i j) := by
      have h : Measurable (fun w => (B.X i w, B.X j w)) := (hmeas i).prodMk (hmeas j)
      exact h ((Set.toFinite {x : B.S × B.S | x.1 = x.2}).measurableSet)
    have hv (i j : B.I) : Integrable (v i j) B.P := (integrable_const 1).indicator (hD i j)
    have hC : Integrable C B.P := by
      apply integrable_finset_sum
      intro i hi
      exact integrable_finset_sum _ (fun j _ => hv i j)
    have hv0 (i j : B.I) (w : Ω) : 0 ≤ v i j w :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) w
    have hdom (w : Ω) : N w ^ 2 ≤ C w := by
      let S := (Finset.univ : Finset B.S).image (fun s => B.bin s w)
      have hS : S.Nonempty := Finset.univ_nonempty.image _
      obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup S hS id
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
      let J := (Finset.univ : Finset B.I).filter (fun i => B.X i w = s)
      have hcard : N w = (J.card : ℝ) := congrArg (fun a : ℕ => (a : ℝ)) he
      have hv1 {i j : B.I} (hi : i ∈ J) (hj : j ∈ J) : v i j w = 1 := by
        have hd : w ∈ D i j := ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm
        exact Set.indicator_of_mem hd _
      calc
        _ = ∑ i ∈ J, ∑ j ∈ J, v i j w := by
          have hf : (∑ i ∈ J, ∑ j ∈ J, v i j w) = ∑ _i ∈ J, ∑ _j ∈ J, (1 : ℝ) :=
            Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hv1 hi hj))
          rw [hf, hcard]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, pow_two]
        _ ≤ _ := by
          apply (Finset.sum_le_sum ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun i _ _ => Finset.sum_nonneg fun j _ => hv0 i j w))
          intro i hi
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun j _ _ => hv0 i j w)
    have hJ : (∫ w, N w ∂B.P)^2 ≤ ∫ w, N w ^ 2 ∂B.P := by
      exact (convexOn_pow 2).map_integral_le (by fun_prop) isClosed_Ici
        (Filter.Eventually.of_forall fun w => by
          change 0 ≤ N w
          positivity) hN hN2
    have hmean (i j : B.I) : (∫ w, v i j w ∂B.P) ≤ (if i = j then 1 else 0) + (Fintype.card B.S : ℝ)⁻¹ := by
      rw [show v i j = (D i j).indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator (hD i j), setIntegral_const, smul_eq_mul, mul_one]
      by_cases h : i = j
      · subst j
        have hD' : D i i = Set.univ := by
          ext w
          simp [D]
        rw [hD', probReal_univ, if_pos rfl]
        exact le_add_of_nonneg_right (by positivity)
      · have hP : B.P (D i j) = (Fintype.card B.S : ENNReal)⁻¹ :=
          collisionProbability_eq_one_div_card B hmeas hUnif hPair i j h
        rw [measureReal_def, hP, ENNReal.toReal_inv, ENNReal.toReal_natCast, if_neg h, zero_add]
    apply Real.le_sqrt_of_sq_le
    refine hJ.trans ((integral_mono hN2 hC hdom).trans ?_)
    unfold C
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hv i j))]
    simp_rw [integral_finset_sum _ (fun j _ => hv _ j)]
    calc
      _ ≤ ∑ i : B.I, ∑ j : B.I, ((if i = j then (1 : ℝ) else 0) + (Fintype.card B.S : ℝ)⁻¹) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hmean i j))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring

end Setup

end BallsAndBins

end

end
