/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.RoundedSmoothnessCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.Theorem_15_3_1

@[expose] public section
open Filter ANTLocal.SEDL ANTLocal.SmoothRelations ANTLocal.Ch15.RoundedSmoothness
open scoped Topology
namespace AntStatements.Ch15

theorem sourceSEFOptimalY_eventually :
    sourceSEFOptimalY =ᶠ[atTop] smoothnessChoice := by
  filter_upwards [cutoff_eventually_ge_two] with n h
  exact max_eq_right h

/-- Exact normalization of the SEF exponent after clamping and integer
rounding. The witness can be used with the book's explicit o(1) error. -/
theorem sourceSEF_exp_error (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      (1+e n)*sedlExponent n (sourceSEFOptimalY n) = (2*Real.sqrt 2+δ n)*subexpScale n := by
  let δ (n : ℕ) := (1+e n)*(sedlExponent n (smoothnessChoice n)/subexpScale n)-2*Real.sqrt 2
  refine ⟨δ, ?_, ?_⟩
  · simpa [δ] using ((((tendsto_const_nhds (x:=(1:ℝ))).add he).mul exponent_ratio).sub
        (tendsto_const_nhds (x:=2*Real.sqrt 2)))
  · filter_upwards [sourceSEFOptimalY_eventually,scale_tendsto.eventually_gt_atTop 0] with n hy hp
    rw [hy]
    dsimp [δ]
    field_simp [hp.ne']
    <;> ring

end AntStatements.Ch15
end
