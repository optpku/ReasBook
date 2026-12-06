/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
/-! SEDL over the prime-power subgroup, using Gaussian elimination over
Z/q^eZ to find a relation vector not wholly divisible by q. The failure event
is q|s and has probability 1/q. The full e-th prime-power valuation condition
is retained. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.PrimePowerSEDL
open ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.SmoothRelations ANTLocal.SEDL
def attemptInput {p : ℕ} (q e y : ℕ) (base target : (ZMod p)ˣ) : List ℤ :=
  [(p:ℤ),(q:ℤ),(e:ℤ),(y:ℤ),(base.val.val:ℤ),(target.val.val:ℤ)]

def ImplementsPrimePower (code : RandomIntRAM.Program) : Prop :=
    ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ p q e : ℕ, ∀ hp : p.Prime, ∀ hq : q.Prime, 1<e →
        letI : Fact p.Prime := ⟨hp⟩
        q^e∣p-1 → ¬ q^(e+1)∣p-1 → ∀ γ α : (ZMod p)ˣ,
          orderOf γ=q^e → α∈Subgroup.zpowers γ → ∀ y : ℕ, 2≤y → y<p →
            let xs := attemptInput q e y γ α
            let k := (primeBase y).card
            ExpectedWithin code xs (DLAttempt γ α (q^e))
              (C*((k:ℝ≥0∞)^2/smoothDensity (p-1) y+(k:ℝ≥0∞)^3)*
                (bitLength (p:ℤ):ℝ≥0∞)^d) storeC storeD ∧
            outcomeProbability code noOracles xs (fun out => out=[0])=(q:ℝ≥0∞)⁻¹

theorem prime_power_discrete_log :
    ∃ code : RandomIntRAM.Program, ImplementsPrimePower code := by sorry
end ANTLocal.Ch15.PrimePowerSEDL
