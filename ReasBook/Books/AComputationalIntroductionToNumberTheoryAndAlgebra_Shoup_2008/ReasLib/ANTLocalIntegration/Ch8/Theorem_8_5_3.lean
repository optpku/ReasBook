/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
import Mathlib.Probability.Moments.Basic

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace AntStatements.Ch8


/-- Printed Theorem 8.24. The three Chernoff inequalities for a nonempty Bernoulli family. -/
theorem chernoff_sample_mean {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (p ε : ℝ) (hp : 0 < p ∧ p < 1) (hε : 0 < ε)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hsuccess : ∀ i, μ.real {ω | X i ω = 1} = p) (hind : iIndepFun X μ) :
    let mean := fun ω => (∑ i, X i ω) / n
    μ.real {ω | ε ≤ mean ω - p} ≤ Real.exp (-n * ε ^ 2 / (2 * (1 - p))) ∧
    μ.real {ω | mean ω - p ≤ -ε} ≤ Real.exp (-n * ε ^ 2 / (2 * p)) ∧
    μ.real {ω | ε ≤ |mean ω - p|} ≤ 2 * Real.exp (-n * ε ^ 2 / 2) := by
      classical
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hquad (s : ℝ) (hs : 0 ≤ s) : Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
        have hq : 0 ≤ 1 - s + s ^ 2 / 2 := by nlinarith [sq_nonneg (s - 1)]
        rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos s)]
        have h := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hs) hq
        calc
          1 ≤ (1 - s + s ^ 2 / 2) * (1 + s + s ^ 2 / 2) := by nlinarith [sq_nonneg (s ^ 2)]
          _ ≤ _ := h
      have lower (Y : Fin n → Ω → ℝ) (r : ℝ) (hr : 0 < r)
          (hY : ∀ i w, Y i w = 0 ∨ Y i w = 1)
          (hYs : ∀ i, μ.real {w | Y i w = 1} = r) (hYi : iIndepFun Y μ) :
          μ.real {w | (∑ i, Y i w) ≤ n * (r - ε)} ≤ Real.exp (-n * ε ^ 2 / (2 * r)) := by
        let t := ε / r
        have ht : 0 ≤ t := (div_pos hε hr).le
        have hm (i : Fin n) : mgf (Y i) μ (-t) = 1 + r * (Real.exp (-t) - 1) := by
          let A : Set Ω := {w | Y i w = 1}
          have hA : MeasurableSet A := (Set.toFinite A).measurableSet
          have hv (w : Ω) : Real.exp (-t * Y i w) =
              1 + A.indicator (fun _ => Real.exp (-t) - 1) w := by
            rcases hY i w with hw | hw <;> simp [A, hw]
          unfold mgf
          simp_rw [hv]
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
            probReal_univ, one_smul, integral_indicator hA, setIntegral_const, smul_eq_mul]
          exact congrArg (fun x : ℝ => 1 + x * (Real.exp (-t) - 1)) (hYs i)
        let S : Ω → ℝ := ∑ i, Y i
        have hb (i : Fin n) : mgf (Y i) μ (-t) ≤ Real.exp (-r * t + r * t ^ 2 / 2) := by
          rw [hm]
          apply le_trans _ (Real.add_one_le_exp _)
          have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (hquad t ht) 1) hr.le
          linarith
        have hsum : mgf S μ (-t) ≤ (Real.exp (-r * t + r * t ^ 2 / 2)) ^ n := by
          rw [show mgf S μ (-t) = ∏ i, mgf (Y i) μ (-t) from
            hYi.mgf_sum (fun i => measurable_of_finite (Y i)) Finset.univ]
          calc
            _ ≤ ∏ _i : Fin n, Real.exp (-r * t + r * t ^ 2 / 2) :=
              Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hb i)
            _ = _ := by simp
        have hset : {w | (∑ i, Y i w) ≤ n * (r - ε)} = {w | S w ≤ n * (r - ε)} := by
          ext w
          simp [S, Finset.sum_apply]
        rw [hset]
        calc
          _ ≤ Real.exp (-(-t) * (n * (r - ε))) * mgf S μ (-t) :=
            measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr ht) Integrable.of_finite
          _ ≤ Real.exp (-(-t) * (n * (r - ε))) * (Real.exp (-r * t + r * t ^ 2 / 2)) ^ n :=
            mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
          _ = _ := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            dsimp [t]
            field_simp [hr.ne']
            ring
      let M : Ω → ℝ := fun w => (∑ i, X i w) / n
      let U : Set Ω := {w | ε ≤ M w - p}
      let L : Set Ω := {w | M w - p ≤ -ε}
      change μ.real U ≤ _ ∧ μ.real L ≤ _ ∧ μ.real {w | ε ≤ |M w - p|} ≤ _
      have hL : μ.real L ≤ Real.exp (-n * ε ^ 2 / (2 * p)) := by
        have he : L = {w | (∑ i, X i w) ≤ n * (p - ε)} := by
          ext w
          change (∑ i, X i w) / n - p ≤ -ε ↔ _
          rw [sub_le_iff_le_add, div_le_iff₀ hn']
          have hh : (-ε + p) * (n : ℝ) = n * (p - ε) := by ring
          rw [hh]
          rfl
        rw [he]
        exact lower X p hp.1 h01 hsuccess hind
      have hU : μ.real U ≤ Real.exp (-n * ε ^ 2 / (2 * (1 - p))) := by
        let Y : Fin n → Ω → ℝ := fun i w => 1 - X i w
        have hY (i : Fin n) (w : Ω) : Y i w = 0 ∨ Y i w = 1 := by
          rcases h01 i w with h | h <;> simp [Y, h]
        have hYs (i : Fin n) : μ.real {w | Y i w = 1} = 1 - p := by
          have he : {w | Y i w = 1} = {w | X i w = 1}ᶜ := by
            ext w
            rcases h01 i w with h | h <;> simp [Y, h]
          rw [he, measureReal_compl (Set.toFinite {w | X i w = 1}).measurableSet, probReal_univ, hsuccess]
        have hYi : iIndepFun Y μ := hind.comp (fun _ x => 1 - x) (fun _ => by fun_prop)
        have he : U = {w | (∑ i, Y i w) ≤ n * ((1 - p) - ε)} := by
          ext w
          change ε ≤ (∑ i, X i w) / n - p ↔ (∑ i, Y i w) ≤ n * ((1 - p) - ε)
          rw [le_sub_iff_add_le, le_div_iff₀ hn']
          simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          constructor <;> intro h <;> linarith
        rw [he]
        exact lower Y (1 - p) (sub_pos.mpr hp.2) hY hYs hYi
      refine ⟨hU, hL, ?_⟩
      have he : {w | ε ≤ |M w - p|} = U ∪ L := by
        ext w
        change ε ≤ |M w - p| ↔ ε ≤ M w - p ∨ M w - p ≤ -ε
        rw [abs_eq_max_neg, le_max_iff, le_neg]
      have hrel (q : ℝ) (hq : 0 < q) (h1 : q ≤ 1) :
          Real.exp (-n * ε ^ 2 / (2 * q)) ≤ Real.exp (-n * ε ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ (by positivity)).mpr
        have h := mul_nonneg (mul_nonneg hn'.le (sq_nonneg ε)) (sub_nonneg.mpr h1)
        nlinarith
      rw [he]
      calc
        μ.real (U ∪ L) ≤ μ.real U + μ.real L := measureReal_union_le _ _
        _ ≤ Real.exp (-n * ε ^ 2 / 2) + Real.exp (-n * ε ^ 2 / 2) :=
          add_le_add (hU.trans (hrel (1 - p) (sub_pos.mpr hp.2) (by linarith [hp.1])))
            (hL.trans (hrel p hp.1 hp.2.le))
        _ = _ := by ring

end AntStatements.Ch8
