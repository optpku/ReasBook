/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2.Rate
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2.Majorant
import ReasLib.Analysis.Convergence.Majorant
import Mathlib.Tactic.Recall

noncomputable section

open Filter

universe u

section ConvergenceRates

variable {E : Type u} [NormedAddCommGroup E]

/-- Helper for Chapter01 Definition 1.5-extra-2: a positive multiple of a geometric sequence
with ratio `β ∈ (0, 1)` converges `Q`-linearly to `0`. -/
private theorem scaledGeometric_hasQLinearConvergenceTo_zero
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasQLinearConvergenceTo (fun k : ℕ ↦ C * β ^ (k + 1)) 0 := by
  refine ⟨β, hβ1, ?_⟩
  refine
    { one_le := ?_
      beta_pos := ?_
      tendsto := ?_
      ratio_tendsto := ?_ }
  · norm_num
  · exact hβ0
  · -- The geometric witness tends to zero because `β ^ n → 0`.
    have hpow : Tendsto (fun n : ℕ ↦ β ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
    simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using hpow.const_mul (C * β)
  · -- The first-order `Q`-ratio is constantly `β`.
    have hratio :
        qErrorRatio (fun k : ℕ ↦ C * β ^ (k + 1)) 0 1 = fun _ : ℕ ↦ β := by
      funext k
      have hkpow : C * β ^ (k + 1) ≠ 0 := by positivity
      calc
        qErrorRatio (fun k : ℕ ↦ C * β ^ (k + 1)) 0 1 k
            = (C * β ^ (k + 2)) / (C * β ^ (k + 1)) := by
                rw [qErrorRatio_apply]
                simp [abs_of_nonneg, hC.le, hβ0.le]
        _ = β := by
          rw [pow_succ']
          field_simp [hkpow]
    rw [hratio]
    simp

/-- Helper for Chapter01 Definition 1.5-extra-2: a positive multiple of a dyadic-geometric
sequence with ratio `β ∈ (0, 1)` converges `Q`-quadratically to `0`. -/
private theorem scaledDyadicGeometric_hasQQuadraticConvergenceTo_zero
    {C β : ℝ} (hC : 0 < C) (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasQQuadraticConvergenceTo (fun k : ℕ ↦ C * β ^ (2 ^ (k + 1 : ℕ))) 0 := by
  refine ⟨C⁻¹, ?_⟩
  refine
    { one_le := by norm_num
      beta_pos := by positivity
      tendsto := ?_
      ratio_tendsto := ?_ }
  · -- The dyadic-geometric witness tends to zero because the exponent `2^(k+1)` diverges.
    have hpow : Tendsto (fun n : ℕ ↦ β ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
    have hexp : Tendsto (fun n : ℕ ↦ 2 ^ (n + 1 : ℕ)) atTop atTop := by
      exact
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp
          (Filter.tendsto_add_atTop_nat 1)
    simpa using (hpow.comp hexp).const_mul C
  · -- The second-order `Q`-ratio is the positive constant `C⁻¹`.
    have hratio :
        qErrorRatio (fun k : ℕ ↦ C * β ^ (2 ^ (k + 1 : ℕ))) 0 2 =
          fun _ : ℕ ↦ C⁻¹ := by
      funext k
      have hkpow : β ^ (2 ^ (k + 1 : ℕ)) ≠ 0 := by
        positivity
      calc
        qErrorRatio (fun k : ℕ ↦ C * β ^ (2 ^ (k + 1 : ℕ))) 0 2 k
            = (C * β ^ (2 ^ (k + 2 : ℕ))) /
                ((C * β ^ (2 ^ (k + 1 : ℕ))) ^ 2) := by
                  rw [qErrorRatio_apply]
                  simp [abs_of_nonneg, hC.le, hβ0.le]
        _ = C⁻¹ := by
          rw [show 2 ^ (k + 2 : ℕ) = 2 ^ (k + 1 : ℕ) * 2 by
            rw [pow_succ']
            ring]
          rw [pow_mul]
          field_simp [hC.ne', hkpow]
    rw [hratio]
    simp

/-- Helper for Chapter01 Definition 1.5-extra-2: a nonnegative scalar sequence that converges
`Q`-linearly to `0` has first `R`-rate strictly below `1`. -/
private theorem rRate_one_lt_one_of_nonneg_hasQLinearConvergenceTo
    {q : ℕ → ℝ} (hqNonneg : ∀ k : ℕ, 0 ≤ q k)
    (hq : HasQLinearConvergenceTo q 0) :
    R[1] q 0 < 1 := by
  rcases hq with ⟨β, hβ1, hβOrder⟩
  obtain ⟨γ, hβγ, hγ1⟩ := exists_between hβ1
  have hγ0 : 0 < γ := lt_trans hβOrder.beta_pos hβγ
  have hratioEvent :
      ∀ᶠ k in atTop, qErrorRatio q 0 1 k < γ :=
    hβOrder.ratio_tendsto.eventually (Iio_mem_nhds hβγ)
  have hnonzeroEvent : ∀ᶠ k in atTop, q k ≠ 0 := hβOrder.eventually_ne
  rcases (eventually_atTop.1 (hratioEvent.and hnonzeroEvent)) with ⟨N, hN⟩
  let A : ℝ := q N / γ ^ (N + 1)
  have hgeom : ∀ m : ℕ, q (N + m) ≤ A * γ ^ (N + m + 1) := by
    intro m
    induction m with
    | zero =>
        have hγpow_ne : γ ^ (N + 1) ≠ 0 := by positivity
        dsimp [A]
        have : q N = q N / γ ^ (N + 1) * γ ^ (N + 1) := by
          field_simp [hγpow_ne]
        simpa using this.le
    | succ m hm =>
        rcases hN (N + m) (Nat.le_add_right N m) with ⟨hkRatio, hkNe⟩
        have hkPos : 0 < q (N + m) := lt_of_le_of_ne (hqNonneg _) (Ne.symm hkNe)
        have hstep : q (N + m + 1) ≤ γ * q (N + m) := by
          have hkRatio' :
              q (N + m + 1) / q (N + m) < γ := by
            simpa [qErrorRatio_apply, abs_of_nonneg, hqNonneg (N + m), hqNonneg (N + m + 1)]
              using hkRatio
          exact (div_lt_iff₀ hkPos).1 hkRatio' |>.le
        calc
          q (N + (m + 1)) = q (N + m + 1) := by simp [Nat.add_assoc]
          _ ≤ γ * q (N + m) := hstep
          _ ≤ γ * (A * γ ^ (N + m + 1)) := by
                gcongr
          _ = A * γ ^ (N + m + 2) := by
                calc
                  γ * (A * γ ^ (N + m + 1))
                      = A * (γ * γ ^ (N + m + 1)) := by ring
                  _ = A * γ ^ (N + m + 2) := by rw [← pow_succ']
          _ = A * γ ^ (N + (m + 1) + 1) := by simp [Nat.add_assoc]
  obtain ⟨η, hγη, hη1⟩ := exists_between hγ1
  have hη0 : 0 < η := lt_trans hγ0 hγη
  have hbase : 1 < η / γ := by
    have hγpos : 0 < γ := hγ0
    field_simp [hγpos.ne']
    linarith
  have hpowTop :
      Tendsto (fun n : ℕ ↦ (η / γ) ^ (N + n + 1)) atTop atTop := by
    convert
      (tendsto_pow_atTop_atTop_of_one_lt hbase).comp (Filter.tendsto_add_atTop_nat (N + 1))
        using 1
    ext n
    simp [Nat.add_assoc, Nat.add_left_comm]
  have hAbsorb :
      ∀ᶠ n in atTop, A ≤ (η / γ) ^ (N + n + 1) := by
    exact (hpowTop.eventually_gt_atTop A).mono fun _ hn ↦ hn.le
  have hEtaBound :
      ∀ᶠ n in atTop, q n ≤ η ^ (n + 1) := by
    rcases (eventually_atTop.1 hAbsorb) with ⟨M, hM⟩
    refine eventually_atTop.2 ⟨N + M, ?_⟩
    intro n hn
    have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
    have hMn : M ≤ n - N := by
      have hn' : M + N ≤ n := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hn
      exact (Nat.le_sub_iff_add_le hNn).2 hn'
    have hA : A ≤ (η / γ) ^ (N + (n - N) + 1) := hM (n - N) hMn
    calc
      q n = q (N + (n - N)) := by rw [Nat.add_sub_of_le hNn]
      _ ≤ A * γ ^ (N + (n - N) + 1) := hgeom (n - N)
      _ ≤ ((η / γ) ^ (N + (n - N) + 1)) * γ ^ (N + (n - N) + 1) := by
            gcongr
      _ = η ^ (N + (n - N) + 1) := by
            have hγpow_ne : γ ^ (N + (n - N) + 1) ≠ 0 := by
              exact pow_ne_zero _ hγ0.ne'
            rw [div_pow, div_eq_mul_inv, mul_assoc]
            field_simp [hγpow_ne]
      _ = η ^ (n + 1) := by rw [Nat.add_sub_of_le hNn]
  have hRootLeEvent :
      ∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 1 n) ≤ η := by
    filter_upwards [hEtaBound] with n hn
    have hrootLe :
        Real.rpow (q n) ((n + 1 : ℝ)⁻¹) ≤ η := by
      exact
        (Real.rpow_inv_le_iff_of_pos (hqNonneg n) hη0.le (by positivity)).2
          (by
            have hpowEq : η ^ ((n : ℝ) + 1) = η ^ (n + 1 : ℕ) := by
              rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
            rw [hpowEq]
            exact hn)
    simpa [rRateExponent_eq, one_div, abs_of_nonneg (hqNonneg n)] using hrootLe
  have hRateLe : R[1] q 0 ≤ η := by
    rw [rRate_eq_limsup]
    have hCobounded :
        Filter.IsCoboundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 1 n)) := by
      change
        ∃ b : ℝ,
          ∀ a : ℝ,
            (∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 1 n) ≤ a) → b ≤ a
      refine ⟨0, ?_⟩
      intro a ha
      rcases ha.exists with ⟨n, hn⟩
      exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn
    have hBounded :
        Filter.IsBoundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 1 n)) := ⟨η, hRootLeEvent⟩
    refine (limsup_le_iff hCobounded hBounded).2 ?_
    · intro y hy
      filter_upwards [hRootLeEvent] with n hn
      exact lt_of_le_of_lt hn hy
  exact lt_of_le_of_lt hRateLe hη1

#check @_root_.rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant

recall _root_.rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant (x : ℕ → E) (xStar : E) :
    rLinearConvergenceTo x xStar ↔
      (0 < R[1] x xStar ∧
        ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0)

recall _root_.rLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant_aux {x : ℕ → E} {xStar : E} (hRpos : 0 < R[1] x xStar) :
    (0 < R[1] x xStar ∧
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant x xStar q ∧
          HasQLinearConvergenceTo q 0) ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQLinearConvergenceTo q 0

/-- Helper for Chapter01 Definition 1.5-extra-2: a nonnegative scalar sequence that converges
`Q`-quadratically to `0` has second `R`-rate strictly below `1`. -/
private theorem rRate_two_lt_one_of_nonneg_hasQQuadraticConvergenceTo
    {q : ℕ → ℝ} (hqNonneg : ∀ k : ℕ, 0 ≤ q k)
    (hq : HasQQuadraticConvergenceTo q 0) :
    R[2] q 0 < 1 := by
  rcases hq with ⟨β, hβOrder⟩
  rcases hβOrder.hasEventualRpowErrorEstimateTo with ⟨C, hCpos, hEstimate⟩
  let B : ℝ := max 1 C
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have hBgeOne : 1 ≤ B := le_max_left 1 C
  have hBgeC : C ≤ B := le_max_right 1 C
  have hScaledTendstoZero : Tendsto (fun k : ℕ ↦ B * q k) atTop (nhds 0) := by
    simpa [B] using (tendsto_const_nhds.mul hβOrder.tendsto)
  have hQuadraticEvent :
      ∀ᶠ k in atTop, q (k + 1) ≤ B * (q k) ^ 2 := by
    filter_upwards [hEstimate] with k hk
    have hk' : q (k + 1) ≤ C * (q k) ^ 2 := by
      simpa [abs_of_nonneg, hqNonneg k, hqNonneg (k + 1), Real.rpow_natCast] using hk
    calc
      q (k + 1) ≤ C * (q k) ^ 2 := hk'
      _ ≤ B * (q k) ^ 2 := by
        gcongr
  have hSmallEvent : ∀ᶠ k in atTop, B * q k < 1 := by
    exact hScaledTendstoZero.eventually (Iio_mem_nhds zero_lt_one)
  rcases (eventually_atTop.1 (hQuadraticEvent.and hSmallEvent)) with ⟨N, hN⟩
  let γ : ℝ := B * q N
  have hγNonneg : 0 ≤ γ := by
    exact mul_nonneg hBpos.le (hqNonneg N)
  have hγLtOne : γ < 1 := by
    simpa [γ] using (hN N le_rfl).2
  have hScaledBound : ∀ m : ℕ, B * q (N + m) ≤ γ ^ (2 ^ m : ℕ) := by
    intro m
    induction m with
    | zero =>
        -- The base case records the chosen small tail value.
        simp [γ]
    | succ m hm =>
        have hstep : q (N + m + 1) ≤ B * (q (N + m)) ^ 2 := by
          simpa [Nat.add_assoc] using (hN (N + m) (Nat.le_add_right N m)).1
        have hscaledStep : B * q (N + m + 1) ≤ (B * q (N + m)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hstep hBpos.le
          simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
        calc
          B * q (N + (m + 1)) = B * q (N + m + 1) := by simp [Nat.add_assoc]
          _ ≤ (B * q (N + m)) ^ 2 := hscaledStep
          _ ≤ (γ ^ (2 ^ m : ℕ)) ^ 2 := by
                exact pow_le_pow_left₀ (mul_nonneg hBpos.le (hqNonneg (N + m))) hm 2
          _ = γ ^ (2 ^ (m + 1) : ℕ) := by
                rw [show 2 ^ (m + 1 : ℕ) = 2 ^ m * 2 by rw [pow_succ']; ring, pow_mul]
  have hGeomBound : ∀ m : ℕ, q (N + m) ≤ γ ^ (2 ^ m : ℕ) := by
    intro m
    have hscale := hScaledBound m
    have hle : q (N + m) ≤ B * q (N + m) := by
      nlinarith [hqNonneg (N + m), hBgeOne]
    exact le_trans hle hscale
  let δ : ℝ := Real.rpow γ (((2 : ℝ) ^ (N + 1 : ℕ))⁻¹)
  have hδLtOne : δ < 1 := by
    have hExpPos : 0 < (((2 : ℝ) ^ (N + 1 : ℕ))⁻¹) := by positivity
    exact Real.rpow_lt_one hγNonneg hγLtOne hExpPos
  have hRootLeEvent :
      ∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 2 n) ≤ δ := by
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hNn : N ≤ n := hn
    have hqGeom : q n ≤ γ ^ (2 ^ (n - N) : ℕ) := by
      rw [show n = N + (n - N) by exact (Nat.add_sub_of_le hNn).symm]
      simpa [Nat.add_sub_of_le hNn] using hGeomBound (n - N)
    have hRootLe :
        Real.rpow (q n) (rRateExponent 2 n) ≤
          Real.rpow (γ ^ (2 ^ (n - N) : ℕ)) (rRateExponent 2 n) := by
      exact Real.rpow_le_rpow (hqNonneg n) hqGeom (rRateExponent_nonneg 2 n)
    have hRootEq :
        Real.rpow (γ ^ (2 ^ (n - N) : ℕ)) (rRateExponent 2 n) = δ := by
      have hr2 : rRateExponent 2 n = (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹) := by
        simp [rRateExponent_eq]
      rw [hr2]
      calc
        Real.rpow (γ ^ (2 ^ (n - N) : ℕ)) (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹)
            = Real.rpow γ (((2 ^ (n - N) : ℕ) : ℝ) * (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹)) := by
                rw [show γ ^ (2 ^ (n - N) : ℕ) = Real.rpow γ (((2 ^ (n - N) : ℕ) : ℝ)) by
                  simpa using (Real.rpow_natCast γ (2 ^ (n - N : ℕ))).symm]
                symm
                exact
                  Real.rpow_mul hγNonneg (((2 ^ (n - N) : ℕ) : ℝ))
                    (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹)
        _ = Real.rpow γ (((2 : ℝ) ^ (N + 1 : ℕ))⁻¹) := by
              congr 2
              have hsum : N + 1 + (n - N) = n + 1 := by
                omega
              have hpowEq :
                  (2 : ℝ) ^ (n + 1 : ℕ) =
                    (2 : ℝ) ^ (N + 1 : ℕ) * (2 : ℝ) ^ (n - N : ℕ) := by
                rw [← pow_add, hsum]
              have hpowNNe : (2 : ℝ) ^ (N + 1 : ℕ) ≠ 0 := by positivity
              have hpowTailNe : (2 : ℝ) ^ (n - N : ℕ) ≠ 0 := by positivity
              calc
                (((2 ^ (n - N) : ℕ) : ℝ) : ℝ) * (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹)
                    = (2 : ℝ) ^ (n - N : ℕ) * (((2 : ℝ) ^ (n + 1 : ℕ))⁻¹) := by simp
                _ = (2 : ℝ) ^ (n - N : ℕ) *
                      (((2 : ℝ) ^ (N + 1 : ℕ) * (2 : ℝ) ^ (n - N : ℕ))⁻¹) := by
                      rw [hpowEq]
                _ = (((2 : ℝ) ^ (N + 1 : ℕ))⁻¹) := by
                      field_simp [hpowNNe, hpowTailNe]
        _ = δ := by rfl
    simpa [rRateExponent_eq, abs_of_nonneg (hqNonneg n)] using hRootLe.trans_eq hRootEq
  have hRateLe : R[2] q 0 ≤ δ := by
    rw [rRate_eq_limsup]
    have hCobounded :
        Filter.IsCoboundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 2 n)) := by
      change
        ∃ b : ℝ,
          ∀ a : ℝ,
            (∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 2 n) ≤ a) → b ≤ a
      refine ⟨0, ?_⟩
      intro a ha
      rcases ha.exists with ⟨n, hn⟩
      exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn
    have hBounded :
        Filter.IsBoundedUnder
          (fun a b : ℝ ↦ a ≤ b)
          atTop
          (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 2 n)) := ⟨δ, hRootLeEvent⟩
    exact (limsup_le_iff hCobounded hBounded).2 fun y hy ↦ by
      filter_upwards [hRootLeEvent] with n hn
      exact lt_of_le_of_lt hn hy
  exact lt_of_le_of_lt hRateLe hδLtOne

/-- Helper for Chapter01 Definition 1.5-extra-2: along a convergent sequence, the textbook
`R`-rate is nonnegative because the defining root sequence is eventually bounded above and
pointwise nonnegative. -/
private theorem rRate_nonneg_of_tendsto_const
    {x : ℕ → E} {xStar : E} (p : RRateOrder)
    (hxTendsto : Tendsto x atTop (nhds xStar)) :
    0 ≤ R[p] x xStar := by
  have hxNorm :
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hxTendsto
    exact hxTendsto
  have hrootBound :
      Filter.IsBoundedUnder
        (fun a b : ℝ ↦ a ≤ b)
        atTop
        (fun k : ℕ ↦ Real.rpow (‖x k - xStar‖) (rRateExponent p k)) := by
    change
      ∃ b : ℝ,
        ∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent p k) ≤ b
    refine ⟨1, ?_⟩
    have hltOne : ∀ᶠ k in atTop, ‖x k - xStar‖ < 1 :=
      hxNorm.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hltOne] with k hk
    exact Real.rpow_le_one (norm_nonneg _) hk.le (rRateExponent_nonneg p k)
  -- Rewrite to the defining limsup and use the pointwise nonnegativity of the root terms.
  rw [rRate_eq_limsup]
  refine le_limsup_of_le hrootBound ?_
  · intro a ha
    rcases ha.exists with ⟨n, hn⟩
    exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn

/-- Helper for Chapter01 Definition 1.5-extra-2: if `R[1] x xStar = 0`, then the root-error
sequence used in the textbook limsup formula tends to `0`. -/
private theorem rootErrorRpow_tendsto_zero_of_rRate_one_eq_zero
    {x : ℕ → E} {xStar : E}
    (hxTendsto : Tendsto x atTop (nhds xStar))
    (hR0 : R[1] x xStar = 0) :
    Tendsto (fun k : ℕ ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k)) atTop (nhds 0) := by
  have hxNorm :
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hxTendsto
    exact hxTendsto
  have hrootBound :
      Filter.IsBoundedUnder
        (fun a b : ℝ ↦ a ≤ b)
        atTop
        (fun k : ℕ ↦ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k)) := by
    change
      ∃ b : ℝ,
        ∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) ≤ b
    refine ⟨1, ?_⟩
    have hltOne : ∀ᶠ k in atTop, ‖x k - xStar‖ < 1 :=
      hxNorm.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hltOne] with k hk
    exact Real.rpow_le_one (norm_nonneg _) hk.le (rRateExponent_nonneg 1 k)
  -- Convert `R[1] = 0` into eventual smallness of the root-error sequence.
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hrootEvent :
      ∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) < ε := by
    have hlimsup : R[1] x xStar < ε := by simpa [hR0] using hε
    exact eventually_lt_of_limsup_lt (by simpa [rRate_eq_limsup] using hlimsup) hrootBound
  rcases (eventually_atTop.1 hrootEvent) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro k hk
  have hrootk : Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) < ε := hN k hk
  have hnonneg : 0 ≤ Real.rpow (‖x k - xStar‖) (rRateExponent 1 k) :=
    Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hrootk

/-- Helper for Chapter01 Definition 1.5-extra-2: a nonnegative scalar sequence with
denominator-safe first-order `Q`-ratio converging to `0` has first `R`-rate equal to `0`. -/
private theorem rRate_one_eq_zero_of_nonneg_hasQRatioConvergenceTo_zero
    {q : ℕ → ℝ} (hqNonneg : ∀ k : ℕ, 0 ≤ q k)
    (hq : HasQRatioConvergenceTo q 0 1 0) :
    R[1] q 0 = 0 := by
  have hRateUpper : ∀ η : ℝ, 0 < η → R[1] q 0 ≤ η := by
    intro η hη
    obtain ⟨γ, hγpos, hγη, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ γ < η ∧ γ < 1 := by
      refine ⟨min (η / 2) (1 / 2), ?_, ?_, ?_⟩
      · positivity
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let δ : ℝ := γ * ((2 : ℝ)⁻¹)
    have hδpos : 0 < δ := by
      dsimp [δ]
      positivity
    have hδltγ : δ < γ := by
      dsimp [δ]
      nlinarith
    have hratioEvent :
        ∀ᶠ k in atTop, qErrorRatio q 0 1 k < δ :=
      hq.ratio_tendsto.eventually (Iio_mem_nhds hδpos)
    have hnonzeroEvent : ∀ᶠ k in atTop, q k ≠ 0 := hq.eventually_ne
    rcases (eventually_atTop.1 (hratioEvent.and hnonzeroEvent)) with ⟨N, hN⟩
    have hgeom : ∀ m : ℕ, q (N + m) ≤ q N * δ ^ m := by
      intro m
      induction m with
      | zero =>
          simp
      | succ m hm =>
          rcases hN (N + m) (Nat.le_add_right N m) with ⟨hkRatio, hkNe⟩
          have hkPos : 0 < q (N + m) := lt_of_le_of_ne (hqNonneg _) (Ne.symm hkNe)
          have hstep : q (N + m + 1) ≤ δ * q (N + m) := by
            have hkRatio' :
                q (N + m + 1) / q (N + m) < δ := by
              simpa [qErrorRatio_apply, abs_of_nonneg, hqNonneg (N + m), hqNonneg (N + m + 1)]
                using hkRatio
            exact (div_lt_iff₀ hkPos).1 hkRatio' |>.le
          calc
            q (N + (m + 1)) = q (N + m + 1) := by simp [Nat.add_assoc]
            _ ≤ δ * q (N + m) := hstep
            _ ≤ δ * (q N * δ ^ m) := by
                  gcongr
            _ = q N * δ ^ (m + 1) := by
                  calc
                    δ * (q N * δ ^ m) = q N * (δ * δ ^ m) := by ring
                    _ = q N * δ ^ (m + 1) := by rw [← pow_succ']
    have hhalfTendsto : Tendsto (fun m : ℕ ↦ q N * ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) := by
      have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa using hpow.const_mul (q N)
    have hgammaPowPos : 0 < γ ^ (N + 1) := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hhalfTendsto (γ ^ (N + 1)) hgammaPowPos
    have hRootLeEvent :
        ∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 1 n) ≤ γ := by
      refine eventually_atTop.2 ⟨N + M, ?_⟩
      intro n hn
      have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
      have hMn : M ≤ n - N := by
        have hsum : M + N ≤ n := by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hn
        exact (Nat.le_sub_iff_add_le hNn).2 hsum
      have hqHalf : q N * ((2 : ℝ)⁻¹) ^ (n - N) ≤ γ ^ (N + 1) := by
        have hdist : dist (q N * ((2 : ℝ)⁻¹) ^ (n - N)) 0 < γ ^ (N + 1) := hM (n - N) hMn
        have hnonneg :
            0 ≤ q N * ((2 : ℝ)⁻¹) ^ (n - N) := by
          exact mul_nonneg (hqNonneg N) (by positivity)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
        exact hdist.le
      have hqBound : q n ≤ γ ^ (n + 1 : ℕ) := by
        calc
          q n = q (N + (n - N)) := by rw [Nat.add_sub_of_le hNn]
          _ ≤ q N * δ ^ (n - N) := hgeom (n - N)
          _ = (q N * ((2 : ℝ)⁻¹) ^ (n - N)) * γ ^ (n - N) := by
                dsimp [δ]
                rw [mul_pow]
                ring
          _ ≤ γ ^ (N + 1) * γ ^ (n - N) := by gcongr
          _ = γ ^ (n + 1 : ℕ) := by
                have hsum : N + 1 + (n - N) = n + 1 := by omega
                rw [← pow_add, hsum]
      have hpowEq : γ ^ ((n : ℝ) + 1) = γ ^ (n + 1 : ℕ) := by
        rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
      have hrootLe :
          Real.rpow (q n) ((n + 1 : ℝ)⁻¹) ≤ γ := by
        exact
          (Real.rpow_inv_le_iff_of_pos (hqNonneg n) hγpos.le (by positivity)).2
            (by simpa [hpowEq] using hqBound)
      simpa [rRateExponent_eq, one_div, abs_of_nonneg (hqNonneg n)] using hrootLe
    have hRateLe : R[1] q 0 ≤ γ := by
      rw [rRate_eq_limsup]
      have hCobounded :
          Filter.IsCoboundedUnder
            (fun a b : ℝ ↦ a ≤ b)
            atTop
            (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 1 n)) := by
        change
          ∃ b : ℝ,
            ∀ a : ℝ,
              (∀ᶠ n in atTop, Real.rpow (‖q n - 0‖) (rRateExponent 1 n) ≤ a) → b ≤ a
        refine ⟨0, ?_⟩
        intro a ha
        rcases ha.exists with ⟨n, hn⟩
        exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn
      have hBounded :
          Filter.IsBoundedUnder
            (fun a b : ℝ ↦ a ≤ b)
            atTop
            (fun n ↦ Real.rpow (‖q n - 0‖) (rRateExponent 1 n)) := ⟨γ, hRootLeEvent⟩
      refine (limsup_le_iff hCobounded hBounded).2 ?_
      intro y hy
      filter_upwards [hRootLeEvent] with n hn
      exact lt_of_le_of_lt hn hy
    exact le_trans hRateLe hγη.le
  have hRateLeZero : R[1] q 0 ≤ 0 := by
    by_contra hpos
    have hRatePos : 0 < R[1] q 0 := lt_of_not_ge hpos
    have hRateSmall := hRateUpper (R[1] q 0 / 2) (by linarith)
    linarith
  exact le_antisymm hRateLeZero (rRate_nonneg_of_tendsto_const 1 hq.tendsto)

#check @_root_.rSuperlinearConvergenceTo_iff_exists_nonneg_qSuperlinearMajorant

#check @_root_.rAtLeastQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant

recall _root_.rQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant (x : ℕ → E) (xStar : E) :
    rQuadraticConvergenceTo x xStar ↔
      (0 < R[2] x xStar ∧
        ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0)

recall _root_.rQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant_aux {x : ℕ → E} {xStar : E} (hRpos : 0 < R[2] x xStar) :
    (0 < R[2] x xStar ∧
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant x xStar q ∧
          HasQQuadraticConvergenceTo q 0) ↔
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant x xStar q ∧
        HasQQuadraticConvergenceTo q 0

/-- Helper: the constant sequence at `xStar` has first `R`-rate equal to `0`. -/
private theorem rRate_one_const_eq_zero (xStar : E) :
    R[(1 : RRateOrder)] (fun _ : ℕ ↦ xStar) xStar = 0 := by
  -- Rewrite the limsup sequence pointwise to the constant zero sequence.
  rw [rRate_eq_limsup]
  have hzero :
      (fun k : ℕ ↦
        Real.rpow (‖(fun _ : ℕ ↦ xStar) k - xStar‖) (rRateExponent 1 k)) =
        fun _ : ℕ ↦ (0 : ℝ) := by
    funext k
    have hk : ((k : ℝ) + 1)⁻¹ ≠ 0 := by
      apply inv_ne_zero
      positivity
    simp [rRateExponent_eq, Real.zero_rpow, hk]
  rw [hzero]
  simp

/-- Helper: the constant sequence at `xStar` has second `R`-rate equal to `0`. -/
private theorem rRate_two_const_eq_zero (xStar : E) :
    R[(2 : RRateOrder)] (fun _ : ℕ ↦ xStar) xStar = 0 := by
  -- Rewrite the limsup sequence pointwise to the constant zero sequence.
  rw [rRate_eq_limsup]
  have hzero :
      (fun k : ℕ ↦
        Real.rpow (‖(fun _ : ℕ ↦ xStar) k - xStar‖) (rRateExponent 2 k)) =
        fun _ : ℕ ↦ (0 : ℝ) := by
    funext k
    have hk : ((2 : ℝ) ^ (k + 1 : ℕ))⁻¹ ≠ 0 := by
      apply inv_ne_zero
      positivity
    simp [rRateExponent_eq, Real.zero_rpow, hk]
  rw [hzero]
  simp

/-- Helper: the geometric sequence `k ↦ (2⁻¹)^(k+1)` is `Q`-linearly convergent to `0`. -/
private theorem geometricHalf_hasQLinearConvergenceTo_zero :
    HasQLinearConvergenceTo (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) 0 := by
  refine ⟨(2 : ℝ)⁻¹, by norm_num, ?_⟩
  refine
    { one_le := by norm_num
      beta_pos := by norm_num
      tendsto := ?_
      ratio_tendsto := ?_ }
  · -- The geometric sequence tends to `0`.
    have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa [pow_succ', mul_comm, mul_left_comm, mul_assoc] using hpow.const_mul ((2 : ℝ)⁻¹)
  · -- Its first-order `Q`-ratio is the constant value `2⁻¹`.
    have hratio :
        qErrorRatio (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) 0 1 =
          fun _ : ℕ ↦ ((2 : ℝ)⁻¹) := by
      funext k
      have hkpow : ((2 : ℝ)⁻¹) ^ (k + 1) ≠ 0 := by
        positivity
      calc
        qErrorRatio (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1)) 0 1 k
            = (((2 : ℝ)⁻¹) ^ (k + 2)) / (((2 : ℝ)⁻¹) ^ (k + 1)) := by
                rw [qErrorRatio_apply]
                simp
        _ = ((2 : ℝ)⁻¹) := by
          rw [pow_succ']
          field_simp [hkpow]
    rw [hratio]
    simp

/-- Helper: the dyadic-geometric sequence `k ↦ (2⁻¹)^(2^(k+1))` is `Q`-quadratically
convergent to `0`. -/
private theorem dyadicGeometricHalf_hasQQuadraticConvergenceTo_zero :
    HasQQuadraticConvergenceTo (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (2 ^ (k + 1 : ℕ))) 0 := by
  refine ⟨1, ?_⟩
  refine
    { one_le := by norm_num
      beta_pos := by norm_num
      tendsto := ?_
      ratio_tendsto := ?_ }
  · -- Compose the geometric decay `((2 : ℝ)⁻¹)^n → 0` with the diverging dyadic exponent.
    have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hexp : Tendsto (fun n : ℕ ↦ 2 ^ (n + 1 : ℕ)) atTop atTop := by
      exact
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp
          (Filter.tendsto_add_atTop_nat 1)
    convert hpow.comp hexp using 1
    ext n
    simp
  · -- The second-order `Q`-ratio is constantly `1`.
    have hratio :
        qErrorRatio (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (2 ^ (k + 1 : ℕ))) 0 2 =
          fun _ : ℕ ↦ (1 : ℝ) := by
      funext k
      have hkpow : ((2 : ℝ)⁻¹) ^ (2 ^ (k + 1 : ℕ)) ≠ 0 := by
        positivity
      calc
        qErrorRatio (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (2 ^ (k + 1 : ℕ))) 0 2 k
            = (((2 : ℝ)⁻¹) ^ (2 ^ (k + 2 : ℕ))) /
                ((((2 : ℝ)⁻¹) ^ (2 ^ (k + 1 : ℕ))) ^ 2) := by
                  rw [qErrorRatio_apply]
                  simp
        _ = (1 : ℝ) := by
          rw [show 2 ^ (k + 2 : ℕ) = 2 ^ (k + 1 : ℕ) * 2 by
            rw [pow_succ']
            ring]
          rw [pow_mul]
          field_simp [hkpow]
    rw [hratio]
    simp

/-- The textbook exact `R`-linear reformulation is false as written on the constant
sequence `fun _ ↦ xStar`. -/
private theorem exactRLinearMajorantCharacterizationFalse
    (xStar : E) :
    ¬ (rLinearConvergenceTo (fun _ ↦ xStar) xStar ↔
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant (fun _ ↦ xStar) xStar q ∧
          HasQLinearConvergenceTo q 0) := by
  intro hExact
  -- The constant sequence admits an explicit geometric `Q`-linear majorant.
  have hMajorant :
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant (fun _ : ℕ ↦ xStar) xStar q ∧
        HasQLinearConvergenceTo q 0 := by
    refine ⟨fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1), ?_⟩
    refine ⟨?_, geometricHalf_hasQLinearConvergenceTo_zero⟩
    constructor
    · intro k
      positivity
    · intro k
      simp
  have hLinear : rLinearConvergenceTo (fun _ : ℕ ↦ xStar) xStar := hExact.mpr hMajorant
  -- But the constant sequence has `R[1] = 0`, so it cannot satisfy the strict positivity clause.
  rcases hLinear with ⟨_, hpos, _⟩
  rw [rRate_one_const_eq_zero xStar] at hpos
  exact (lt_irrefl 0) hpos

#check @_root_.rLinearConvergenceTo_imp_exists_nonneg_qLinearMajorant

/-- The analogous exact `R`-quadratic majorant characterization is also false:
the constant sequence `fun _ ↦ xStar` is not `rQuadraticConvergenceTo`, but it
still admits nonnegative scalar majorants converging `Q`-quadratically to `0`.
The honest repair is the broader equivalence
`rAtLeastQuadraticConvergenceTo_iff_exists_nonneg_qQuadraticMajorant` together
with the exact-owner forward implication below. -/
private theorem exactRQuadraticMajorantCharacterizationFalse
    (xStar : E) :
    ¬ (rQuadraticConvergenceTo (fun _ ↦ xStar) xStar ↔
        ∃ q : ℕ → ℝ,
          IsNonnegErrorMajorant (fun _ ↦ xStar) xStar q ∧
          HasQQuadraticConvergenceTo q 0) := by
  intro hExact
  -- The constant sequence admits an explicit dyadic-geometric `Q`-quadratic majorant.
  have hMajorant :
      ∃ q : ℕ → ℝ,
        IsNonnegErrorMajorant (fun _ : ℕ ↦ xStar) xStar q ∧
        HasQQuadraticConvergenceTo q 0 := by
    refine ⟨fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (2 ^ (k + 1 : ℕ)), ?_⟩
    refine ⟨?_, dyadicGeometricHalf_hasQQuadraticConvergenceTo_zero⟩
    constructor
    · intro k
      positivity
    · intro k
      simp
  have hQuadratic : rQuadraticConvergenceTo (fun _ : ℕ ↦ xStar) xStar := hExact.mpr hMajorant
  -- But the constant sequence has `R[2] = 0`, so it cannot satisfy the strict positivity clause.
  rcases hQuadratic with ⟨_, hpos, _⟩
  rw [rRate_two_const_eq_zero xStar] at hpos
  exact (lt_irrefl 0) hpos

#check @_root_.rQuadraticConvergenceTo_imp_exists_nonneg_qQuadraticMajorant

end ConvergenceRates
