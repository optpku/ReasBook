/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.RoundedSmoothnessCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.Theorem_15_1_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_2_SmoothCount
import Mathlib.Tactic

/-! The actual rejection density at the rounded smoothness cut-off in
Theorems 15.3 and 15.6. The error comes from the proved smooth-number
estimate of §15.1. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ANTLocal.Ch15.OptimalSmoothDensity
open ANTLocal.SmoothRelations ANTLocal.SEDL

private def scale (x : ℝ) := Real.sqrt (Real.log x * Real.log (Real.log x))
private def rootRatio (x : ℝ) := Real.sqrt (Real.log (Real.log x)/Real.log x)
private def cutoff (x : ℝ) := Real.exp ((1/Real.sqrt 2)*scale x)

private theorem scale_top : Tendsto scale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

private theorem ratio_zero : Tendsto rootRatio atTop (𝓝 0) := by
  have hl : Tendsto (fun v : ℝ => Real.log v / v) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  unfold rootRatio
  simpa [Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp (hl.comp Real.tendsto_log_atTop)

private theorem identities : ∀ᶠ x : ℝ in atTop,
    0 < Real.log x ∧ 0 < scale x ∧ 0 < rootRatio x ∧
    scale x = Real.log x * rootRatio x ∧ Real.log (Real.log x) = scale x * rootRatio x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with x h
  have p := Real.log_pos h
  have t : 0 < Real.log x := by linarith
  have r := Real.sq_sqrt (div_nonneg p.le t.le)
  have s := Real.sq_sqrt (mul_nonneg t.le p.le)
  have sr : 0 < rootRatio x := Real.sqrt_pos.mpr (div_pos p t)
  have sp : 0 < scale x := Real.sqrt_pos.mpr (mul_pos t p)
  change rootRatio x ^ 2 = _ at r
  change scale x ^ 2 = _ at s
  have r' := (eq_div_iff t.ne').mp r
  have h1 : scale x = Real.log x * rootRatio x := by
    apply (sq_eq_sq₀ sp.le (mul_nonneg t.le sr.le)).mp
    rw [mul_pow, s]
    nlinarith only [congrArg (fun a : ℝ => Real.log x*a) r']
  exact ⟨t, sp, sr, h1, by rw [h1]; nlinarith only [r']⟩

private theorem cutoff_over_log : Tendsto (fun x : ℝ => cutoff x / Real.log x) atTop atTop := by
  let a : ℝ := 1/Real.sqrt 2
  have ha : 0 < a := by dsimp [a]; positivity
  have h := (scale_top.const_mul_atTop (show 0 < a/2 by positivity))
  apply tendsto_atTop_mono' _ _ (Real.tendsto_exp_atTop.comp h)
  filter_upwards [identities, ratio_zero.eventually (gt_mem_nhds (show 0 < a/2 by positivity))]
    with x hi hr
  change Real.exp (a/2*scale x) ≤ Real.exp (a*scale x) / Real.log x
  rw [← Real.exp_log hi.1, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  rw [hi.2.2.2.2]
  nlinarith [mul_le_mul_of_nonneg_left hr.le hi.2.1.le]

private theorem log_over_log_cutoff :
    Tendsto (fun x : ℝ => Real.log x / Real.log (cutoff x)) atTop atTop := by
  let a : ℝ := 1 / Real.sqrt 2
  have ha : 0 < a := by dsimp [a]; positivity
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [identities,
    ratio_zero.eventually (gt_mem_nhds (show 0 < 1/(a*(|M|+1)) by positivity))]
      with x hi hr
  change M ≤ Real.log x / Real.log (Real.exp (a*scale x))
  rw [Real.log_exp]
  apply (le_div_iff₀ (mul_pos ha hi.2.1)).mpr
  have hm : M ≤ |M|+1 := by linarith [le_abs_self M]
  have R := (lt_div_iff₀ (show 0 < a*(|M|+1) by positivity)).mp hr
  rw [hi.2.2.2.1]
  calc
    M * (a * (Real.log x * rootRatio x)) ≤ (|M|+1) * (a * (Real.log x * rootRatio x)) :=
      mul_le_mul_of_nonneg_right hm (by positivity [hi.1, hi.2.2.1])
    _ ≤ Real.log x := by nlinarith only [mul_le_mul_of_nonneg_left R.le hi.1.le]

/-- The rounded factor bound is strictly below the integer argument for
all sufficiently large inputs. -/
theorem cutoff_lt_input : ∀ᶠ n : ℕ in atTop, smoothnessChoice n < n := by
  have h := (log_over_log_cutoff.eventually_gt_atTop 1).filter_mono le_rfl
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually identities, eventually_ge_atTop 1] with n hy hi hn
  have hp : 0 < Real.log (cutoff n) := by
    rw [cutoff, Real.log_exp]
    positivity [hi.2.1]
  have hyp := (lt_div_iff₀ hp).mp hy
  have hc : cutoff n < n := by
    have hcn : 0 < cutoff n := Real.exp_pos _
    have hnn : (0:ℝ) < n := by exact_mod_cast hn
    exact (Real.log_lt_log_iff hcn hnn).mp (by simpa only [one_mul] using hyp)
  apply (Nat.floor_lt (Real.exp_pos _).le).mpr
  exact hc

/-- Normalize the genuine count (including the integer floor) by the
constant in the source's optimal rejection exponent. -/
theorem count_lower :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ) * Real.exp ((-Real.sqrt 2 + e n)*subexpScale n) ≤
      (_root_.Ch15.smoothCount (smoothnessChoice n) n : ℝ) := by
  obtain ⟨d,hd,hn⟩ := _root_.Ch15.smoothCount_lowerBound cutoff cutoff_over_log log_over_log_cutoff
  refine ⟨fun n => d n * Real.sqrt 2, ?_, ?_⟩
  · have dt := (Asymptotics.isLittleO_one_iff ℝ).mp hd
    simpa [Function.comp_def] using (dt.comp tendsto_natCast_atTop_atTop).mul_const (Real.sqrt 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hn,
    tendsto_natCast_atTop_atTop.eventually identities] with n h hi
  rw [Nat.floor_natCast] at h
  convert h using 2
  congr 1
  rw [cutoff, Real.log_exp]
  change (-Real.sqrt 2 + d n * Real.sqrt 2)*scale n = _
  have hsq : scale n ^ 2 = Real.log n * Real.log (Real.log n) :=
    Real.sq_sqrt (mul_nonneg hi.1.le (by rw [hi.2.2.2.2]; positivity [hi.2.1,hi.2.2.1]))
  field_simp [hi.2.1.ne']
  rw [hsq]
  ring
  rfl

/-- The book's smooth-count convention and the program's actual positive
representatives count exactly the same integers. -/
theorem program_count (x y : ℕ) :
    smoothCount x y = _root_.Ch15.smoothCount y x := by
  classical
  unfold smoothCount _root_.Ch15.smoothCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨ha,hd⟩
    exact ⟨ha, fun p hp => hd.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  · rintro ⟨ha,hd⟩
    exact ⟨ha, ha.1, fun p hp hpa => hd p (Nat.mem_primeFactors.mpr ⟨hp,hpa,by omega⟩)⟩

private theorem count_before {n y : ℕ} (h : ¬ Smooth y n) :
    smoothCount (n-1) y = smoothCount n y := by
  classical
  unfold smoothCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨⟨h1,by omega⟩,h3⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    have : a ≠ n := fun ha => h (ha ▸ h3)
    exact ⟨⟨h1,by omega⟩,h3⟩

/-- The inverse acceptance density appearing in the IntRAM time
contract, with the actual representative interval [1,n−1]. -/
theorem inverse_density_upper :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ¬ Smooth (smoothnessChoice n) n →
      ((n-1:ℕ):ℝ) / (smoothCount (n-1) (smoothnessChoice n) : ℝ) ≤
      Real.exp ((Real.sqrt 2 + e n)*subexpScale n) := by
  obtain ⟨e,he,h⟩ := count_lower
  refine ⟨fun n => -e n, by simpa using he.neg, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hl hn hs
  rw [←program_count,←count_before hs] at hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (0:ℝ) < smoothCount (n-1) (smoothnessChoice n) :=
    lt_of_lt_of_le (mul_pos hn' (Real.exp_pos _)) hl
  have hnle : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  apply (div_le_iff₀ hc).mpr
  rw [show (Real.sqrt 2 + -e n)*subexpScale n = -((-Real.sqrt 2 +e n)*subexpScale n) by ring,
    Real.exp_neg, inv_mul_eq_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr ((mul_le_mul_of_nonneg_right hnle (Real.exp_pos _).le).trans hl)

private theorem prime_count_le (y : ℕ) : (primeBase y).card ≤ y := by
  have h : primeBase y ⊆ Finset.Icc 1 y := by
    intro p hp
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨b.one_lt.le, Nat.le_of_lt_succ (Finset.mem_range.mp a)⟩
  simpa [Nat.card_Icc] using Finset.card_le_card h

private theorem bit_length_upper : ∀ᶠ n : ℕ in atTop,
    (ANTLocal.IntRAM.bitLength n : ℝ) ≤ (1+1/Real.log 2)*Real.log n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n h hn
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  let w := n.size-1
  have hw : w<n.size := by dsimp [w]; omega
  have hz := Nat.lt_size.mp hw
  have hr : (2:ℝ)^w ≤ n := by exact_mod_cast hz
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hlog
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq := (le_div_iff₀ hl).mpr hlog
  have hsize : n.size = w+1 := by dsimp [w]; omega
  change ((max 1 n.size : ℕ):ℝ) ≤ _
  rw [max_eq_right (show 1 ≤ n.size from hs), hsize, Nat.cast_add, Nat.cast_one]
  calc
    (w:ℝ)+1 ≤ Real.log n / Real.log 2 +Real.log n := add_le_add hq h
    _ = _ := by ring

/-- Every fixed power of the actual binary input length costs o(S) on
the logarithmic scale used in the source. -/
theorem bit_length_log_ratio : Tendsto
    (fun n : ℕ => Real.log (ANTLocal.IntRAM.bitLength n) / subexpScale n) atTop (𝓝 0) := by
  let A := 1+1/Real.log 2
  have ha : 0 < A := by dsimp [A]; positivity
  have small : Tendsto (fun n : ℕ => Real.log A / subexpScale n + rootRatio n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      ((RoundedSmoothness.scale_tendsto.inv_tendsto_atTop.const_mul (Real.log A)).add
        (ratio_zero.comp tendsto_natCast_atTop_atTop))
  apply squeeze_zero' _ _ small
  · filter_upwards [] with n
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.sqrt_nonneg _)
  filter_upwards [bit_length_upper,tendsto_natCast_atTop_atTop.eventually identities] with n h hi
  have hs : subexpScale n=scale n := rfl
  have hb : 0 < (ANTLocal.IntRAM.bitLength n : ℝ) := by
    have : 1 ≤ ANTLocal.IntRAM.bitLength n := le_max_left _ _
    exact_mod_cast this
  have hu := Real.log_le_log hb h
  change _ ≤ Real.log (A * _) at hu
  rw [Real.log_mul ha.ne' hi.1.ne',hi.2.2.2.2] at hu
  rw [hs]
  apply (div_le_iff₀ hi.2.1).mpr
  calc
    _ ≤ _ := hu
    _ = _ := by field_simp [hi.2.1.ne']

end ANTLocal.Ch15.OptimalSmoothDensity
