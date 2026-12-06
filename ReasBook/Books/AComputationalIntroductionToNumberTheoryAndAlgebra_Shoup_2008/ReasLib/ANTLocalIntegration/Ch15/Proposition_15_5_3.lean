/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.QuadraticSieveProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_5_3_SieveCost
/-! Complete exponent after the cut-off JSON formula. Sieve length is
selected as twice (k+1)/σhat; this constant has no effect on the o(1) exponent.
The relation-density hypothesis is explicit. There is no unproved assertion
that the resulting root of one is nontrivial. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.QSTotalTime
open ANTLocal.QuadraticSieve ANTLocal.QuadraticSieveProgram ANTLocal.SmoothRelations
open ANTLocal.RandomIntRAM
theorem total_time (Y : ℕ → ℕ)
    (hY : ANTLocal.SEDL.SubexponentialParameter Y (1/2))
    (hDensity : RelationDensityHeuristic Y (fun n => selectedZ n (Y n))) :
    ∃ code : RandomIntRAM.Program, Implements code ∧
      ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n →
        (∀ p∈primeBase (Y n), Nat.Coprime p n) →
        (primeBase (Y n)).card+1 ≤ goodCount n (Y n) (selectedZ n (Y n)) ∧
        expectedTime code noOracles [(n:ℤ),(Y n:ℤ),(selectedZ n (Y n):ℤ)] ≤
          ENNReal.ofReal (Real.exp ((1+ε)*squareExponent n (Y n))) := by sorry
/-- A concrete doubling schedule finds the first sufficient range. When the
heuristic supplies enough relations by the estimated range, the total
work of all preceding rounds has the same exponential bound. -/
theorem doubling_finds_enough_relations (Y : ℕ → ℕ)
    (hY : ANTLocal.SEDL.SubexponentialParameter Y (1/2))
    (hDensity : RelationDensityHeuristic Y (fun n => selectedZ n (Y n))) :
    ∃ code : RandomIntRAM.Program, ∃ storeC storeD : ℕ,
      ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n →
        (∀ p∈primeBase (Y n), Nat.Coprime p n) →
        ExpectedWithin code [(n:ℤ),(Y n:ℤ)]
          (fun out => ∃ j : ℕ, let z := (Y n) * 2^j
            z ≤ 2 * selectedZ n (Y n) ∧
            (∀ i<j, goodCount n (Y n) ((Y n)*2^i) < (primeBase (Y n)).card+1) ∧
            certificateOutput n (Y n) z out)
          (ENNReal.ofReal (Real.exp ((1+ε)*squareExponent n (Y n)))) storeC storeD := by sorry

end ANTLocal.Ch15.QSTotalTime
namespace ANTLocal.Ch15.QSTotalTime
/-- Preserve the legacy chapter exponent API, while actual time above is
measured by the new finite-program contract rather than by naming a bound. -/
theorem legacy_exponent_bridge (n y : ℝ) :
    Ch15.totalExponent n y=ANTLocal.SmoothRelations.quadraticSieveExponent n y := rfl
end ANTLocal.Ch15.QSTotalTime
