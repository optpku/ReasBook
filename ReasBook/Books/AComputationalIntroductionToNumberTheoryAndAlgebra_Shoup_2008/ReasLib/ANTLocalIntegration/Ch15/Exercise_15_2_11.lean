/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RootGameRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
/-! The RSA challenge/solution game, both parts. A winning index must be
unqueried in the actual interaction log. All computation steps and oracle
invocations are counted. Part (b) is a genuine time/query tradeoff via the
smoothness bound; zero solution queries are not claimed at the part-(a) cost.
No assertion that every nonzero residue modulo pq is a unit is used. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.RootGame
open ANTLocal.RootGameRAM ANTLocal.SmoothRelations ANTLocal.IntRAM
theorem unique_oracle_answers (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (he : e.Prime) (hen : e<p*q) (hdiv : ¬ e∣(p-1)*(q-1)) :
    ∀ a : ℕ, 1≤a → a<p*q →
      ∃! b : ℕ, 1≤b ∧ b<p*q ∧ (b:ZMod (p*q))^e=(a:ZMod (p*q)) := by sorry
theorem subexponential_winning_strategy :
    ∃ code : RootGameRAM.Program, ∃ c : ℝ, 0<c ∧ ∃ d storeC storeD : ℕ,
      ∀ ε : ℝ, 0<ε → ∃ X : ℕ, ∀ p q e x : ℕ, X≤x →
        p.Prime → q.Prime → p≠q → e.Prime → e<p*q →
        (¬ e∣(p-1)*(q-1)) → ∀ hx : 0<x, x<p*q →
          letI : NeZero x := ⟨Nat.ne_of_gt hx⟩
          ∀ R : ℕ → ℕ, ValidRootOracle (p*q) e R →
            winProbability code [(p*q:ℤ),(e:ℤ),(x:ℤ)] (p*q) e x R=1 ∧
            expectedTime code [(p*q:ℤ),(e:ℤ),(x:ℤ)] x R ≤
              ENNReal.ofReal (Real.exp ((c+ε)*subexpScale x)*(bitLength (p*q:ℤ):ℝ)^d) ∧
            StoreBound code [(p*q:ℤ),(e:ℤ),(x:ℤ)] x R storeC storeD := by sorry

/-- Smaller factor bases need fewer expensive solution calls, at the cost
of more cheap challenges. The bound charges every actual solution call. -/
theorem smoothness_query_tradeoff :
    ∃ code : RootGameRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ y : ℕ, 1≤y → ∀ p q e x : ℕ, p.Prime → q.Prime → p≠q → e.Prime → e<p*q →
          (¬ e∣(p-1)*(q-1)) → ∀ hx : 0<x, y≤x → x<p*q →
            letI : NeZero x := ⟨Nat.ne_of_gt hx⟩
            ∀ R : ℕ → ℕ, ValidRootOracle (p*q) e R →
              winProbability code [(p*q:ℤ),(e:ℤ),(x:ℤ),(y:ℤ)] (p*q) e x R=1 ∧
              expectedSolutionCalls code [(p*q:ℤ),(e:ℤ),(x:ℤ),(y:ℤ)] x R ≤ (primeBase y).card ∧
              expectedTime code [(p*q:ℤ),(e:ℤ),(x:ℤ),(y:ℤ)] x R ≤
                C*((((primeBase y).card+1:ℕ):ℝ≥0∞)^2/smoothDensity x y+
                  (((primeBase y).card+1:ℕ):ℝ≥0∞)^3)*(bitLength (p*q:ℤ):ℝ≥0∞)^d ∧
              StoreBound code [(p*q:ℤ),(e:ℤ),(x:ℤ),(y:ℤ)] x R storeC storeD := by sorry
end ANTLocal.Ch15.RootGame
