/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
/-! Equation (15.5), including the assumptions (15.4) and the actual
finite-program cost. This is an upper bound, not an assertion of optimal
expected running time. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLAnalysis
open ANTLocal.SEDL ANTLocal.SmoothRelations ANTLocal.RandomIntRAM
theorem prime_base_log_asymptotic :
    Filter.Tendsto (fun y : ℕ => Real.log ((primeBase y).card:ℝ)/Real.log y)
      Filter.atTop (nhds 1) := by sorry
theorem sedl_general_time :
    ∃ code : RandomIntRAM.Program, Implements code ∧
      ∀ Y : ℕ → ℕ, ∀ lam : ℝ, SubexponentialParameter Y lam →
        ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ p q : ℕ, N≤p →
          ∀ hp : p.Prime, ∀ hq : q.Prime,
            letI : Fact p.Prime := ⟨hp⟩
            letI : Fact q.Prime := ⟨hq⟩
            q∣p-1 → ¬ q^2∣p-1 → ∀ γ α : (ZMod p)ˣ,
              orderOf γ=q → α∈Subgroup.zpowers γ →
              expectedTime code noOracles (input q (Y p) γ α) ≤
                ENNReal.ofReal (Real.exp ((1+ε)*sedlExponent p (Y p))) := by sorry

/-- Chebyshev gives the factor-base size, and any fixed polynomial in the
input bit length contributes only the negligible source logarithmic term. -/
theorem prime_base_card_theta :
    Asymptotics.IsTheta Filter.atTop (fun y : ℕ => ((primeBase y).card : ℝ))
      (fun y : ℕ => (y : ℝ) / Real.log y) := by sorry

theorem sedl_bitlength_log_negligible (Y : ℕ → ℕ) (lam : ℝ)
    (hY : SubexponentialParameter Y lam) (d : ℕ) :
    Asymptotics.IsLittleO Filter.atTop (fun p : ℕ => (d : ℝ) * Real.log p.size)
      (fun p : ℕ => min (Real.log (Y p)) (Real.log p / Real.log (Y p))) := by sorry

end ANTLocal.Ch15.SEDLAnalysis
