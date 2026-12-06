/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_2_MaxLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_5_MaxLoadGrowth
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_5_MaxLoadGrowth
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch8.Proposition_8_6_1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# `Theorem 8.6.5` (`Theorem 8.29`): expected maximum load with `n` balls in `n` bins

Source statement (chosen-balls numbering `Theorem 8.29`, label `Theorem 8.6.5`): suppose
`{X i}_{i ∈ I}` is mutually independent, that each `X i` is uniformly distributed over `S`
(the standing assumption of §8.6), and that the number of bins equals the number of balls,
`m = n`. Then

`E[M] ≤ (1 + o(1)) · log n / log log n`,

where `n = |I|`, `m = |S|` and `M = B.maxBin` is the maximum load.

The `(1 + o(1))` factor is formalized along the asymptotic index `n = |I|`: there is an error
sequence `e → 0` such that `E[M] ≤ (1 + e n) · log n / log log n` for all sufficiently
large `n` and every setup of size `n` satisfying the source hypotheses. The proof's ingredients
(`P[M ≥ k] ≤ n / k!`, `F(n) ∼ log n / log log n`, `E[M] ≤ F(n) + 1`) remain the supporting
API of `Proposition 8.6.1` and `Remark 8.6.2`; they are not re-asserted here.
-/

open MeasureTheory Filter Asymptotics

noncomputable section

public section

universe u

namespace BallsAndBins

variable {Ω : Type u} [MeasurableSpace Ω]

/-- `Theorem 8.6.5` (`Theorem 8.29`). Suppose `{X i}_{i ∈ I}` is mutually independent, each
`X i` is uniformly distributed over the bin set `S`, and the number of bins equals the number of
balls, `m = n`. Then `E[M] ≤ (1 + o(1)) · log n / log log n`: there is an error sequence `e` with
`e n → 0`, for all sufficiently large `n`, every setup of size `n` satisfying these hypotheses
obeys `E[M] ≤ (1 + e n) · log n / log log n`, where `M = maxBin` and
`E[M] = ∫ ω, (M ω : ℝ) ∂P`. The probability law of `P` is the field
`Setup.isProbabilityMeasure`, registered as an instance of `Setup`, so the integral really is
the expectation `E[M]`; and `iIndepFun (fun i : B.I ↦ B.X i) B.P` is the genuine mutual
independence of the coordinate family `{X i}`, not the trivial self-independence of a single
function. The factor `1 + e n` is the entire `o(1)` content of the bound; the random variables
`X i` are assumed measurable, as in the sibling `Theorem 8.6.3`. -/
theorem expectedMaxLoad_asymptotic_le :
    ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ (B : Setup Ω) [MeasurableSingletonClass B.S],
        Fintype.card B.I = n → (∀ i, Measurable (B.X i)) →
        ProbabilityTheory.iIndepFun (fun i : B.I ↦ B.X i) B.P →
        B.IsUniform → Fintype.card B.I = Fintype.card B.S →
          (∫ ω, (B.maxBin ω : ℝ) ∂B.P) ≤ (1 + e n) * expectedMaxLoadSlope n := by
            have hExpected (B : Setup Ω) [MeasurableSingletonClass B.S] (hmeas : ∀ i, Measurable (B.X i))
                (hind : ProbabilityTheory.iIndepFun (fun i : B.I ↦ B.X i) B.P)
                (hunif : B.IsUniform) (hcard : Fintype.card B.I = Fintype.card B.S) :
                (∫ ω, (B.maxBin ω : ℝ) ∂B.P) ≤ (Nat.factorialThreshold (Fintype.card B.I) : ℝ) + 1 := by
              classical
              letI : IsProbabilityMeasure B.P := B.isProbabilityMeasure
              let n := Fintype.card B.I
              let t := Nat.factorialThreshold n
              let U := (Finset.univ : Finset B.I).powersetCard (t + 1)
              let D (s : B.S) (J : Finset B.I) : Set Ω := ⋂ i ∈ J, B.X i ⁻¹' {s}
              let v (s : B.S) (J : Finset B.I) := (D s J).indicator (fun _ => (1 : ℝ))
              let W (w : Ω) : ℝ := ∑ s : B.S, ∑ J ∈ U, v s J w
              have hm (s : B.S) (J : Finset B.I) : MeasurableSet (D s J) := by
                unfold D
                exact J.measurableSet_biInter fun i _ => hmeas i (measurableSet_singleton s)
              have hmarg (s : B.S) (i : B.I) : B.P (B.X i ⁻¹' {s}) = (n : ENNReal)⁻¹ := by
                rw [← Measure.map_apply (hmeas i) (measurableSet_singleton s), hunif i]
                have he : Fintype.card B.S = n := hcard.symm
                simp [ProbabilityTheory.uniformOn_univ, he]
              have hmass (s : B.S) (J : Finset B.I) : B.P (D s J) = (n : ENNReal)⁻¹ ^ J.card := by
                unfold D
                rw [hind.meas_biInter (fun i _ => ⟨{s}, measurableSet_singleton s, rfl⟩)]
                simp only [hmarg, Finset.prod_const]
              have hmem (s : B.S) (J : Finset B.I) (w : Ω) :
                  w ∈ D s J ↔ ∀ i ∈ J, B.X i w = s := by
                simp [D]
              have hvInt (s : B.S) (J : Finset B.I) : Integrable (v s J) B.P :=
                (integrable_const 1).indicator (hm s J)
              have hW : Integrable W B.P := by
                apply integrable_finsetSum
                intro s _
                exact integrable_finsetSum _ (fun j _ => hvInt s j)
              have hv0 (s : B.S) (J : Finset B.I) (w : Ω) : 0 ≤ v s J w :=
                Set.indicator_nonneg (fun _ _ => zero_le_one) w
              have choose_ge (m : ℕ) : m - t ≤ m.choose (t + 1) := by
                induction m with
                | zero => simp
                | succ m ih =>
                  by_cases h : t ≤ m
                  · have hp := Nat.choose_pos h
                    have hsub : m.succ - t = m - t + 1 := by omega
                    rw [hsub, show m.succ.choose (t + 1) = m.choose t + m.choose (t + 1) from
                      Nat.choose_succ_succ m t]
                    exact (Nat.add_le_add ih hp).trans_eq (Nat.add_comm _ _)
                  · have hz : m + 1 - t = 0 := by omega
                    simp [hz]
              have hpoint (w : Ω) : (B.maxBin w : ℝ) ≤ (t : ℝ) + W w := by
                let S := (Finset.univ : Finset B.S).image (fun s => B.bin s w)
                have hS : S.Nonempty := Finset.univ_nonempty.image _
                obtain ⟨k,hk,hmax⟩ := Finset.exists_mem_eq_sup S hS id
                obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hk
                let J₀ := (Finset.univ : Finset B.I).filter (fun i => B.X i w = s)
                let V := J₀.powersetCard (t + 1)
                have hVs : V ⊆ U := Finset.powersetCard_mono (Finset.subset_univ J₀)
                have hv1 (J : Finset B.I) (hJ : J ∈ V) : v s J w = 1 := by
                  apply Set.indicator_of_mem
                  apply (hmem s J w).2
                  intro i hi
                  exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hJ).1 hi)).2
                have hV : (V.card : ℝ) ≤ W w := by
                  calc
                    _ = ∑ J ∈ V, v s J w := by
                      rw [Finset.sum_congr rfl hv1]
                      simp
                    _ ≤ ∑ J ∈ U, v s J w := by
                      exact Finset.sum_le_sum_of_subset_of_nonneg hVs (fun j _ _ => hv0 s j w)
                    _ ≤ W w := by
                      exact Finset.single_le_sum (fun s _ => Finset.sum_nonneg (fun j _ => hv0 s j w))
                        (Finset.mem_univ s)
                have hcardV : V.card = (B.maxBin w).choose (t + 1) := by
                  rw [Finset.card_powersetCard]
                  congr 1
                  exact hmax.symm
                have hh : B.maxBin w ≤ t + V.card := by
                  have hcount := choose_ge (B.maxBin w)
                  rw [← hcardV] at hcount
                  omega
                have hr : (B.maxBin w : ℝ) ≤ (t : ℝ) + V.card := by exact_mod_cast hh
                exact hr.trans (add_le_add le_rfl hV)
              have hmean (s : B.S) (J : Finset B.I) (hJ : J ∈ U) :
                  (∫ w, v s J w ∂B.P) = (n : ℝ)⁻¹ ^ (t + 1) := by
                have hj : J.card = t + 1 := (Finset.mem_powersetCard.mp hJ).2
                change (∫ w, (D s J).indicator (1 : Ω → ℝ) w ∂B.P) = _
                rw [integral_indicator_one (hm s J), measureReal_def, hmass, ENNReal.toReal_pow,
                  ENNReal.toReal_inv, ENNReal.toReal_natCast, hj]
              have hmeanW : (∫ w, W w ∂B.P) = (n : ℝ) * ((n.choose (t + 1) : ℕ) : ℝ) * (n : ℝ)⁻¹ ^ (t + 1) := by
                unfold W
                rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun j _ => hvInt s j))]
                have hinner (s : B.S) : (∫ w, ∑ J ∈ U, v s J w ∂B.P) =
                    (n.choose (t + 1) : ℝ) * (n : ℝ)⁻¹ ^ (t + 1) := by
                  rw [integral_finsetSum _ (fun j _ => hvInt s j)]
                  calc
                    _ = ∑ _ ∈ U, (n : ℝ)⁻¹ ^ (t + 1) := Finset.sum_congr rfl (fun j hj => hmean s j hj)
                    _ = _ := by simp [U, Finset.card_powersetCard, nsmul_eq_mul, n]
                simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                rw [← hcard, mul_assoc]
              have hn : 0 < (n : ℝ) := by
                exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B.I)
              have hfac : n ≤ (t + 1).factorial :=
                (Nat.factorialThreshold_spec n).trans (Nat.factorial_le (Nat.le_succ t))
              have htail : (∫ w, W w ∂B.P) ≤ 1 := by
                rw [hmeanW]
                calc
                  _ ≤ (n : ℝ) * ((n : ℝ) ^ (t + 1) / ((t + 1).factorial : ℝ)) * (n : ℝ)⁻¹ ^ (t + 1) := by
                    gcongr
                    exact Nat.choose_le_pow_div (t + 1) n
                  _ = (n : ℝ) / ((t + 1).factorial : ℝ) * ((n : ℝ) ^ (t + 1) * (n : ℝ)⁻¹ ^ (t + 1)) := by
                    ring
                  _ = (n : ℝ) / ((t + 1).factorial : ℝ) := by
                    rw [← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, mul_one]
                  _ ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hfac)
              calc
                _ ≤ ∫ w, (t : ℝ) + W w ∂B.P := by
                  exact integral_mono_of_nonneg (ae_of_all _ (fun w => by positivity))
                    ((integrable_const (t : ℝ)).add hW) (ae_of_all _ hpoint)
                _ = (t : ℝ) + ∫ w, W w ∂B.P := by
                  rw [integral_add (integrable_const (t : ℝ)) hW, integral_const, probReal_univ, one_smul]
                _ ≤ _ := add_le_add le_rfl htail
            let A : ℕ → ℝ := fun n ↦ (Nat.factorialThreshold n : ℝ) + 1
            have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
              Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
            have hpos : ∀ᶠ n : ℕ in atTop, 0 < expectedMaxLoadSlope n := by
              filter_upwards [hlog.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
              unfold expectedMaxLoadSlope
              exact div_pos (zero_lt_one.trans hn) (Real.log_pos hn)
            have hratio : Tendsto (fun n ↦ A n / expectedMaxLoadSlope n) atTop (nhds 1) := by
              have ne : ∀ᶠ n : ℕ in atTop, expectedMaxLoadSlope n ≠ 0 :=
                hpos.mono fun _ h ↦ h.ne'
              have he : Asymptotics.IsEquivalent atTop A expectedMaxLoadSlope :=
                factorialThreshold_add_one_isEquivalent_log_div_log
              simpa only [Pi.div_def] using (Asymptotics.isEquivalent_iff_tendsto_one ne).1 he
            refine ⟨fun n ↦ A n / expectedMaxLoadSlope n - 1, ?_, ?_⟩
            · have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
              simpa only [sub_self] using hratio.sub hc
            · filter_upwards [hpos] with n hn
              intro B _ hsize hmeas hind hunif hcard
              have heq : (1 + (A n / expectedMaxLoadSlope n - 1)) * expectedMaxLoadSlope n = A n := by
                rw [show 1 + (A n / expectedMaxLoadSlope n - 1) = A n / expectedMaxLoadSlope n by ring,
                  div_mul_cancel₀ (A n) hn.ne']
              rw [heq]
              simpa only [A, hsize] using hExpected B hmeas hind hunif hcard

end BallsAndBins

end
