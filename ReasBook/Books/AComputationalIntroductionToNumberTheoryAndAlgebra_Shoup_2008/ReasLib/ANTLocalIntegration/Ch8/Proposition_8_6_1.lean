/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_6_1_Atlas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_6_1_FactorialThreshold
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_6_1_QuotientTail
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_6_2
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proposition 8.6.1: `E[M] ≤ F(n) + 1 ∼ log n / log log n`

Closing estimate of the proof of Theorem 8.29 (§8.6, balls and bins). For the experiment
`B : BallsAndBins.Setup Ω` with `n = |I|` balls, `M = B.maxBin` is the maximum load and
`k ↦ B.maxLoadTail k` is `P[M ≥ k]`.

The source splits `E[M] = ∑_{k ≥ 1} P[M ≥ k]` at `k = F(n)` into the block `1 ≤ k ≤ F(n)`,
bounded by `F(n) · 1` since each probability is at most one, and the block `k > F(n)`, bounded by
`∑_{k > F(n)} n/k! ≤ ∑_{ℓ ≥ 1} 2^{-ℓ} = 1` using Claims 1 and 2 and the halving observation
(`Nat.div_factorial_half`, `Nat.sum_div_factorial_tail_le_one`). Hence `E[M] ≤ F(n) + 1`.

The identity `E[M] = ∑_{k ≥ 1} P[M ≥ k]` is the bridge
`BallsAndBins.Setup.sum_maxLoadTail_toReal_eq_expectedMaxLoad`; the sharper estimate
`P[M ≥ k] ≤ n/k!` for `k ≥ F(n)` (Claims 1 and 2) is the explicit hypothesis `hTail`.
-/

open MeasureTheory

universe u

public section

namespace BallsAndBins

namespace Setup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The sum-of-tails identity for the concrete maximum load: `E[M] = ∑_{k ≥ 1} P[M ≥ k]`, with
the tail sum indexed from `k = 0` as `∑' k, P[M ≥ k+1]` and each probability taken as a real
number via `ENNReal.toReal`. -/
theorem sum_maxLoadTail_toReal_eq_expectedMaxLoad (B : Setup Ω) (hM : Measurable B.maxBin)
    (hSummable : Summable fun k : ℕ ↦ (B.maxLoadTail (k + 1)).toReal) :
    B.expectedMaxLoad = ∑' k : ℕ, (B.maxLoadTail (k + 1)).toReal := sorry

/-- Tail real terms are nonnegative, the point at which the `ℝ≥0∞`-valued tail is converted. -/
theorem maxLoadTail_toReal_nonneg (B : Setup Ω) (k : ℕ) :
    0 ≤ (B.maxLoadTail k).toReal :=
  ENNReal.toReal_nonneg

/-- The finite block `∑_{1 ≤ k ≤ F(n)} P[M ≥ k]` of the source split. -/
noncomputable def maxLoadRangeSum (B : Setup Ω) : ℝ :=
  ∑ k ∈ Finset.range (Nat.factorialThreshold (Fintype.card B.I)), (B.maxLoadTail (k + 1)).toReal

/-- The tail block `∑_{k > F(n)} P[M ≥ k]`, written as `∑_{ℓ ≥ 0} P[M ≥ F(n)+1+ℓ]`. -/
noncomputable def maxLoadTailSum (B : Setup Ω) : ℝ :=
  ∑' ℓ : ℕ, (B.maxLoadTail (Nat.factorialThreshold (Fintype.card B.I) + ℓ + 1)).toReal

/-- The finite block is bounded by `F(n)`, each tail probability being at most one. -/
theorem maxLoadRangeSum_le (B : Setup Ω) :
    B.maxLoadRangeSum ≤ (Nat.factorialThreshold (Fintype.card B.I) : ℝ) := sorry

/-- The tail block is bounded by one: the halving of `n/k!` and `P[M ≥ k] ≤ n/k!` give
`∑_{ℓ ≥ 0} P[M ≥ F(n)+1+ℓ] ≤ ∑_{ℓ ≥ 1} 2^{-ℓ} = 1`. -/
theorem maxLoadTailSum_le_one (B : Setup Ω)
    (hTail : ∀ k : ℕ, Nat.factorialThreshold (Fintype.card B.I) ≤ k →
      (B.maxLoadTail k).toReal ≤ (Fintype.card B.I : ℝ) / (k.factorial : ℝ))
    (hSummable : Summable fun k : ℕ ↦ (B.maxLoadTail (k + 1)).toReal) :
    B.maxLoadTailSum ≤ 1 := sorry

/-- Companion of the split: the finite block `∑_{k=1}^{F(n)} P[M ≥ k]` and the tail
`∑_{ℓ ≥ 0} P[M ≥ F(n)+1+ℓ]` add up to `E[M]`. -/
theorem expectedMaxLoad_eq_rangeSum_add_tail (B : Setup Ω) (hM : Measurable B.maxBin)
    (hSummable : Summable fun k : ℕ ↦ (B.maxLoadTail (k + 1)).toReal) :
    B.expectedMaxLoad = B.maxLoadRangeSum + B.maxLoadTailSum := sorry

end Setup

end BallsAndBins

namespace Nat

open Filter Asymptotics

/-- The source's observation that `n/k!` at least halves at each step: for `n ≥ 1` and
`max (F(n)) 2 ≤ k`, the next quotient `n/(k+1)!` is at most half of `n/k!`. Both quotients are
natural-number floor quotients, so the estimate uses `2 · (n/k!) ≥ 2 · (k+1)`; the side condition
`2 ≤ k` is genuinely needed because the factorial ratio `(k+1)!/k! = k+1` equals `2` at `k = 1`. -/
theorem div_factorial_half {n k : ℕ} (hn : 0 < n)
    (hk : max (factorialThreshold n) 2 ≤ k) :
    ((n / ((k + 1) !) : ℕ) : ℝ) ≤ ((n / (k !) : ℕ) : ℝ) / 2 := sorry

end Nat

namespace BallsAndBins

open Filter

/-- Proposition 8.6.1 (2): `F(n) + 1` is asymptotically equivalent to
`log n / log log n`: adding the constant `1` to `F(n) ∼ log n / log log n` (Claim 2 of the
source, recorded as
`BallsAndBins.factorialThreshold_isEquivalent`) does not change the leading term. -/
theorem factorialThreshold_add_one_isEquivalent_log_div_log :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ (Nat.factorialThreshold n : ℝ) + 1)
      (fun m : ℕ ↦ Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := by
        let K : ℕ → ℝ := fun n ↦ Nat.factorialThreshold n
        let L : ℕ → ℝ := fun n ↦ Real.log (K n)
        let X : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
        let Q : ℕ → ℝ := fun n ↦ X n / (K n * L n)
        have hk : Tendsto Nat.factorialThreshold atTop atTop := by
          apply tendsto_atTop.mpr
          intro m
          filter_upwards [eventually_gt_atTop m.factorial] with n hn
          by_contra! h
          have hle := Nat.factorial_le (Nat.le_of_lt h)
          exact (not_lt_of_ge ((Nat.factorialThreshold_spec n).trans hle)) hn
        have hK : Tendsto K atTop atTop := tendsto_natCast_atTop_atTop.comp hk
        have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hK
        have hX : Tendsto X atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        have hkpos : ∀ᶠ n : ℕ in atTop, 1 < K n := hK.eventually (eventually_gt_atTop (1 : ℝ))
        have hLpos : ∀ᶠ n : ℕ in atTop, 0 < L n := hkpos.mono fun _ hn ↦ Real.log_pos hn
        have hXpos : ∀ᶠ n : ℕ in atTop, 1 < X n := hX.eventually (eventually_gt_atTop (1 : ℝ))
        have hbounds : ∀ᶠ n : ℕ in atTop,
            1 - (L n)⁻¹ - (K n)⁻¹ ≤ Q n ∧ Q n ≤ 1 := by
          filter_upwards [hk.eventually (eventually_ge_atTop (2 : ℕ)),
            eventually_ge_atTop (1 : ℕ), hkpos, hLpos] with n hk2 hn hkn hln
          let k := Nat.factorialThreshold n
          have hk2' : 2 ≤ k := hk2
          have hk0 : 0 < k := by omega
          have hkR : 0 < K n := zero_lt_one.trans hkn
          have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have h_prev : (k - 1).factorial < n := by
            by_contra! h
            have hmin : k ≤ k - 1 := Nat.factorialThreshold_min (by omega) h
            omega
          have h_fac : k.factorial ≤ n * k := by
            have he : (k - 1) + 1 = k := by omega
            calc
              k.factorial = ((k - 1) + 1).factorial := congrArg Nat.factorial he.symm
              _ = k * (k - 1).factorial := by rw [Nat.factorial_succ, he]
              _ ≤ n * k := by simpa only [mul_comm n k] using (mul_le_mul_left' h_prev.le k)
          have hlo : X n ≤ Real.log (k.factorial : ℝ) :=
            Real.log_le_log hnR (by exact_mod_cast Nat.factorialThreshold_spec n)
          have hi : Real.log (k.factorial : ℝ) ≤ X n + L n := by
            calc
              _ ≤ Real.log ((n : ℝ) * K n) := by
                apply Real.log_le_log (by positivity)
                change (k.factorial : ℝ) ≤ (n : ℝ) * (k : ℝ)
                exact_mod_cast h_fac
              _ = _ := Real.log_mul hnR.ne' hkR.ne'
          have hpow : Real.log (k.factorial : ℝ) ≤ K n * L n := by
            rw [show K n * L n = Real.log ((k : ℝ) ^ k) by rw [Real.log_pow]]
            exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
          have hconst : 0 ≤ Real.log (2 * Real.pi) :=
            Real.log_nonneg (by linarith [Real.two_le_pi])
          have hs := Stirling.le_log_factorial_stirling hk0.ne'
          change K n * L n - K n + L n / 2 + Real.log (2 * Real.pi) / 2 ≤ _ at hs
          constructor
          · change _ ≤ X n / (K n * L n)
            apply (le_div_iff₀ (mul_pos hkR hln)).2
            have h_calc :
                (1 - (L n)⁻¹ - (K n)⁻¹) * (K n * L n) = K n * L n - K n - L n := by
              field_simp [hkR.ne', hln.ne'] <;> ring
            rw [h_calc]
            linarith
          · change X n / (K n * L n) ≤ 1
            exact (div_le_iff₀ (mul_pos hkR hln)).2 (by simpa using hlo.trans hpow)
        have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
        have hKinv : Tendsto (fun n ↦ (K n)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hK
        have hLinv : Tendsto (fun n ↦ (L n)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hL
        have hlo : Tendsto (fun n ↦ 1 - (L n)⁻¹ - (K n)⁻¹) atTop (nhds 1) := by
          simpa only [sub_zero] using (hc.sub hLinv).sub hKinv
        have hQ : Tendsto Q atTop (nhds 1) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hc
            (hbounds.mono fun _ hn ↦ hn.1) (hbounds.mono fun _ hn ↦ hn.2)
        have hlogQ : Tendsto (fun n ↦ Real.log (Q n)) atTop (nhds 0) := by
          simpa only [Real.log_one] using hQ.log one_ne_zero
        have hlogDiv1 : Tendsto (fun n ↦ Real.log (Q n) / L n) atTop (nhds 0) := by
          simpa only [div_eq_mul_inv, zero_mul] using hlogQ.mul hLinv
        have hlogDiv2 : Tendsto (fun n ↦ Real.log (L n) / L n) atTop (nhds 0) :=
          Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
        have hlogratio : Tendsto (fun n ↦ Real.log (X n) / L n) atTop (nhds 1) := by
          have hsum : Tendsto (fun n ↦ 1 + Real.log (Q n) / L n + Real.log (L n) / L n)
              atTop (nhds 1) := by
            simpa only [add_zero] using (hc.add hlogDiv1).add hlogDiv2
          apply hsum.congr'
          filter_upwards [hkpos, hLpos, hXpos] with n hk hL hX
          have hk0 : 0 < K n := zero_lt_one.trans hk
          have hx0 : 0 < X n := zero_lt_one.trans hX
          have hq0 : 0 < Q n := div_pos hx0 (mul_pos hk0 hL)
          have he : X n = Q n * (K n * L n) := by
            symm
            exact div_mul_cancel₀ (X n) (mul_pos hk0 hL).ne'
          have hlog : Real.log (X n) = Real.log (Q n) + L n + Real.log (L n) := by
            rw [he, Real.log_mul hq0.ne' (mul_pos hk0 hL).ne', Real.log_mul hk0.ne' hL.ne']
            change _ + (L n + _) = _
            ring
          rw [hlog]
          field_simp [hL.ne'] <;> ring
        apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).2
        · have h1 : Tendsto (fun n ↦ 1 + (K n)⁻¹) atTop (nhds 1) := by
            simpa only [add_zero] using hc.add hKinv
          have htotal : Tendsto (fun n ↦ (1 + (K n)⁻¹) * (Real.log (X n) / L n) / Q n)
              atTop (nhds 1) := by
            simpa only [Pi.div_def, one_mul, div_one] using (h1.mul hlogratio).div hQ one_ne_zero
          apply htotal.congr'
          filter_upwards [hkpos, hLpos, hXpos] with n hk hL hX
          have hk0 : 0 < K n := zero_lt_one.trans hk
          have hx0 : 0 < X n := zero_lt_one.trans hX
          have hxlog : 0 < Real.log (X n) := Real.log_pos hX
          change (1 + (K n)⁻¹) * (Real.log (X n) / L n) / (X n / (K n * L n)) =
            (K n + 1) / (X n / Real.log (X n))
          field_simp [hk0.ne', hL.ne', hx0.ne', hxlog.ne'] <;> ring
        · filter_upwards [hXpos] with n hn
          exact (div_pos (zero_lt_one.trans hn) (Real.log_pos hn)).ne'

namespace Setup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Proposition 8.6.1 (1): the expectation is at most `F(n) + 1`. Here `n = Fintype.card B.I`,
`hTail` is the source bound `P[M ≥ k] ≤ n/k!` for `k ≥ F(n)` (Claims 1 and 2), and `hSummable`
makes the real tail series convergent so that it may be split at `F(n)`. The source bounds the
`k ≤ F(n)` block by `F(n) · 1` (`maxLoadRangeSum_le`) and the `k > F(n)` block by
`∑_{ℓ ≥ 1} 2^{-ℓ} = 1` via the halving of `n/k!` (`maxLoadTailSum_le_one`). -/
theorem expectedMaxLoad_le_factorialThreshold_add_one (B : Setup Ω)
    (hTail : ∀ k : ℕ, Nat.factorialThreshold (Fintype.card B.I) ≤ k →
      (B.maxLoadTail k).toReal ≤ (Fintype.card B.I : ℝ) / (k.factorial : ℝ))
    (hSummable : Summable fun k : ℕ ↦ (B.maxLoadTail (k + 1)).toReal) :
    B.expectedMaxLoad ≤ (Nat.factorialThreshold (Fintype.card B.I) : ℝ) + 1 := sorry

end Setup

end BallsAndBins

end
