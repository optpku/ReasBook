/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
open Filter
open scoped Topology
namespace ANTLocal.Ch15.RoundedSmoothness
open ANTLocal.SmoothRelations ANTLocal.SEDL

theorem scale_tendsto : Tendsto subexpScale atTop atTop := by
  have h : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp (h.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp h))

/-- The logarithm of the integer smoothness cut-off has the same leading
constant as the real parameter in the source. -/
theorem rounded_log_ratio : Tendsto
    (fun n => Real.log (smoothnessChoice n) / subexpScale n) atTop (𝓝 (1 / Real.sqrt 2)) := by
  let a : ℝ := 1 / Real.sqrt 2
  let y (n : ℕ) := Real.exp (a*subexpScale n)
  have ap : 0<a := by dsimp [a]; positivity
  have high : Tendsto y atTop atTop := Real.tendsto_exp_atTop.comp (scale_tendsto.const_mul_atTop ap)
  have frac : Tendsto (fun n => (⌊y n⌋₊ : ℝ)/(y n)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp high
  have logfrac := (Real.continuousAt_log one_ne_zero).tendsto.comp frac
  have small : Tendsto (fun n => Real.log ((⌊y n⌋₊ : ℝ)/(y n))*(subexpScale n)⁻¹) atTop (𝓝 0) := by
    simpa using logfrac.mul scale_tendsto.inv_tendsto_atTop
  have est := small.add (tendsto_const_nhds (x:=a))
  apply (tendsto_congr' ?_).mp (show Tendsto
    (fun n => Real.log ((⌊y n⌋₊ : ℝ)/(y n))*(subexpScale n)⁻¹+a) atTop (𝓝 a) by simpa using est)
  filter_upwards [high.eventually_ge_atTop 1, scale_tendsto.eventually_gt_atTop 0] with n bound positive
  have fy : 0 < ⌊y n⌋₊ := Nat.floor_pos.mpr bound
  have fy' : (⌊y n⌋₊ : ℝ) ≠ 0 := by exact_mod_cast fy.ne'
  have py : y n ≠ 0 := (Real.exp_pos _).ne'
  change Real.log ((⌊y n⌋₊ : ℝ)/y n)*(subexpScale n)⁻¹+a =
    Real.log (⌊y n⌋₊ : ℝ) / subexpScale n
  rw [Real.log_div fy' py,show Real.log (y n)=a*subexpScale n from Real.log_exp _]
  field_simp [positive.ne']
  ring

/-- Substituting the actual integer bound in both terms of the book's
maximum gives the constant 2 sqrt(2) in the dominant exponent. -/
theorem exponent_ratio : Tendsto
    (fun n : ℕ => sedlExponent n (smoothnessChoice n) / subexpScale n)
    atTop (𝓝 (2*Real.sqrt 2)) := by
  let a : ℝ := 1/Real.sqrt 2
  let u (n : ℕ) := Real.log (smoothnessChoice n)/subexpScale n
  have u_lim : Tendsto u atTop (𝓝 a) := rounded_log_ratio
  have ap : 0<a := by dsimp [a]; positivity
  have combined : Tendsto (fun n => max ((u n)⁻¹+2*u n) (3*u n))
      atTop (𝓝 (max (a⁻¹+2*a) (3*a))) :=
    ((u_lim.inv₀ ap.ne').add (tendsto_const_nhds.mul u_lim)).max (tendsto_const_nhds.mul u_lim)
  have aa : a=Real.sqrt 2/2 := by
    dsimp [a]; have sq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    field_simp; nlinarith
  have ainv : a⁻¹=Real.sqrt 2 := by simp [a]
  rw [ainv,aa,max_eq_left (by linarith [Real.sqrt_nonneg 2]),show Real.sqrt 2+2*(Real.sqrt 2/2)=2*Real.sqrt 2 by ring] at combined
  apply (tendsto_congr' ?_).mp combined
  filter_upwards [scale_tendsto.eventually_gt_atTop 0, u_lim.eventually (lt_mem_nhds ap)] with n sp up
  have lpos : 0 < Real.log (smoothnessChoice n) := by
    change 0 < _ / _ at up
    exact (div_pos_iff_of_pos_right sp).mp up
  have rad : 0 ≤ Real.log (n:ℝ)*Real.log (Real.log (n:ℝ)) :=
    le_of_lt (Real.sqrt_pos.mp sp)
  have eq : subexpScale n ^ 2=Real.log (n:ℝ)*Real.log (Real.log (n:ℝ)) := Real.sq_sqrt rad
  change max ((u n)⁻¹+2*u n) (3*u n)=_ / subexpScale n
  rw [sedlExponent, ← max_div_div_right sp.le _ _]
  congr 1
  · dsimp [u]
    field_simp [sp.ne',lpos.ne']; nlinarith only [eq]
  · dsimp [u];ring

theorem cutoff_eventually_ge_two : ∀ᶠ n : ℕ in atTop, 2 ≤ smoothnessChoice n := by
  have up := Real.tendsto_exp_atTop.comp
    (scale_tendsto.const_mul_atTop (show 0 < (1:ℝ) / Real.sqrt 2 by positivity))
  filter_upwards [up.eventually_ge_atTop (2:ℝ)] with n h
  exact Nat.le_floor h

/-- Convert the limiting exponent into the epsilon bound used in the
machine specification, including any vanishing relative cost error. -/
theorem exponent_with_error (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (1+e n)*sedlExponent n (smoothnessChoice n) ≤ (2*Real.sqrt 2+ε)*subexpScale n := by
  have hc : Tendsto (fun n : ℕ => (1+e n)*
      (sedlExponent n (smoothnessChoice n)/subexpScale n)) atTop (𝓝 (2*Real.sqrt 2)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add he).mul exponent_ratio
  filter_upwards [hc.eventually (gt_mem_nhds (show 2*Real.sqrt 2 < 2*Real.sqrt 2+ε by linarith)),
    scale_tendsto.eventually_gt_atTop 0] with n hn hp
  apply (div_le_iff₀ hp).mp
  simpa only [mul_div_assoc] using hn.le

end ANTLocal.Ch15.RoundedSmoothness
end
