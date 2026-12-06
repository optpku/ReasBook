/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
public import Mathlib.Data.Nat.Totient
/-! Factorization-free full-group SEDL. Extra independent relation vectors
give independent uniform s-values modulo p−1. The exact failure probability
below makes the advantage of a few additional relations explicit. The input
does not contain the factorization of p−1. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.FactorizationFreeSEDL
open ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.SmoothRelations
theorem full_group_discrete_log :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ p : ℕ, ∀ hp : p.Prime,
        letI : Fact p.Prime := ⟨hp⟩
        ∀ γ α : (ZMod p)ˣ, orderOf γ=p-1 →
          ∀ y ℓ : ℕ, 2≤y → y<p → 1≤ℓ →
            let k := (primeBase y).card
            let xs := [(p:ℤ),(y:ℤ),(ℓ:ℤ),(γ.val.val:ℤ),(α.val.val:ℤ)]
            ExpectedWithin code xs (DLAttempt γ α (p-1))
              (C*(((k+ℓ):ℝ≥0∞)^2/smoothDensity (p-1) y+((k+ℓ):ℝ≥0∞)^3)*
                (bitLength (p:ℤ):ℝ≥0∞)^d) storeC storeD ∧
            outcomeProbability code noOracles xs (fun out => out=[0])=
              (1-(Nat.totient (p-1):ℝ≥0∞)/(p-1:ℝ≥0∞))^ℓ := by sorry
theorem extra_relations_cost (k ℓ : ℕ) (hk : 0<k) (hℓ : ℓ≤k) (σ : ℝ)
    (hσ : 0<σ) :
    ((k+ℓ:ℕ):ℝ)^2/σ+((k+ℓ:ℕ):ℝ)^3 ≤ 8*((k:ℝ)^2/σ+(k:ℝ)^3) := by sorry
end ANTLocal.Ch15.FactorizationFreeSEDL
