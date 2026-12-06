/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFMachineLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPhysicalTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRealCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFAsymptoticCost
import Mathlib.Tactic
@[expose] public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal.SmoothRelations ANTLocal.SEDL ANTLocal.RandomIntRAM AntStatements.Ch15

theorem expected_cost {n y:ℕ} [NeZero n] (v:SourceSEFValid n y):
    expectedTime program noOracles [(n:ℤ),(y:ℤ)] ≤ ENNReal.ofReal (realCost n y):=by
  classical
  have T:0<n.totient:=Nat.totient_pos.mpr (by have:=v.1;omega)
  have D:0<smoothCount (n-1) y:=by
    apply Finset.card_pos.mpr
    exact ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by have:=v.1;omega⟩,
      ⟨by decide,fun q pr dvd=>(pr.not_dvd_one dvd).elim⟩⟩⟩
  have pos:(0:ℝ)<(n.totient*smoothCount (n-1) y:ℕ):=by exact_mod_cast Nat.mul_pos T D
  apply (physical_time v).trans_eq
  unfold realCost
  dsimp only
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos pos,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num: (0:ℝ)≤2)]
  simp only [ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]

/-- The physical clock with the book's rounded cutoff has the leading
constant 2√2 and a vanishing error term. -/
theorem expected_asymptotic:
    ∃ error:ℕ→ℝ,Tendsto error atTop (𝓝 0) ∧ ∀ᶠ n:ℕ in atTop, ∀v:SourceSEFValid n (smoothnessChoice n),
      expectedTime program noOracles [(n:ℤ),(smoothnessChoice n:ℤ)] ≤
        ENNReal.ofReal (Real.exp ((2*Real.sqrt 2+error n)*subexpScale n)):=by
  obtain ⟨err,cv,asym⟩:=asymptotic_cost 100000000 3 (by decide)
  refine ⟨err,cv,?_⟩
  filter_upwards [asym] with n hi v
  letI : NeZero n:=⟨by have:=v.1;omega⟩
  exact (expected_cost v).trans (ENNReal.ofReal_le_ofReal ((real_cost_bound v).trans (hi v)))

theorem specialize (cut:ℕ→ℕ) (eq:cut=ᶠ[atTop] smoothnessChoice):
    ∃ error:ℕ→ℝ,Tendsto error atTop (𝓝 0) ∧ ∀ᶠ n:ℕ in atTop,∀v:SourceSEFValid n (cut n),
      letI : NeZero n:=⟨by have:=v.1;omega⟩
      SourceSEFMachineLaw program n (cut n) v ∧
        expectedTime program noOracles [(n:ℤ),(cut n:ℤ)] ≤ ENNReal.ofReal (Real.exp ((2*Real.sqrt 2+error n)*subexpScale n)) ∧
        outcomeProbability program noOracles [(n:ℤ),(cut n:ℤ)] (fun out=>out=[-1]) ≤ 1/2:=by
  obtain ⟨err,cv,rest⟩:=expected_asymptotic
  refine ⟨err,cv,?_⟩
  filter_upwards [eq,rest] with n hc hi v
  letI : NeZero n:=⟨by have:=v.1;omega⟩
  have done:=machine_law v
  exact ⟨done.1,by simpa only [hc] using hi (hc ▸ v),done.2⟩
end ANTLocal.Ch15.SEFMachine
