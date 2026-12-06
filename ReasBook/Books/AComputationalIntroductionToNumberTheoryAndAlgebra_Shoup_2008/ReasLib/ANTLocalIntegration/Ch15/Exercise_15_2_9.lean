/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_2_8
/-! Prime-order discrete logarithms without assuming q² does not divide
p−1: lift to the q-primary subgroup and repeat the prime-power algorithm.
Repetition gives zero error and only a constant expected-cost factor. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.AlwaysSuccessfulSEDL
open ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.SmoothRelations
theorem arbitrary_valuation_prime_order :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ p q : ℕ, ∀ hp : p.Prime, ∀ hq : q.Prime,
        letI : Fact p.Prime := ⟨hp⟩
        q∣p-1 → ∀ γ α : (ZMod p)ˣ, orderOf γ=q → α∈Subgroup.zpowers γ →
          ∀ y : ℕ, 2≤y → y<p →
            let k := (primeBase y).card
            ExpectedWithin code [(p:ℤ),(q:ℤ),(y:ℤ),(γ.val.val:ℤ),(α.val.val:ℤ)]
              (DLSuccess γ α q)
              (C*((k:ℝ≥0∞)^2/smoothDensity (p-1) y+(k:ℝ≥0∞)^3)*
                (bitLength (p:ℤ):ℝ≥0∞)^d) storeC storeD := by sorry

open ANTLocal.Ch15.PrimePowerSEDL

/-- For q-adic valuation above one, a solver can use a generator of the
full q-primary subgroup. The two logarithms relative to that generator
determine the desired logarithm after dividing by q^(e-1). -/
theorem prime_order_log_from_two_primary_logs (p q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (he : 0 < e) (β γ α : (ZMod p)ˣ) (hβ : orderOf β = q^e)
    (hγ : orderOf γ=q) (u v : ℕ) (hu : β^u=γ) (hv : β^v=α)
    (hα : α∈Subgroup.zpowers γ) :
    q^(e-1)∣u ∧ q^(e-1)∣v ∧
    ∀ x : ℕ, x<q →
      γ^x=α ↔ ((u / q^(e-1) : ℕ) : ZMod q) * (x:ZMod q) = ((v / q^(e-1) : ℕ) : ZMod q) := by sorry

/-- The always-successful solver pays at most a constant times the maximum
actual expected cost of the two prime-power calls over allowed bases.
The comparison uses the real executions of the previous exercise's
implementation, with its polynomial setup overhead included. -/
theorem actual_prime_power_runtime_comparison :
    ∃ attempt solve : RandomIntRAM.Program, ImplementsPrimePower attempt ∧
      ∃ K storeC storeD : ℕ, 0<K ∧
      ∀ p q e : ℕ, ∀ hp : p.Prime, ∀ hq : q.Prime, 1<e →
        letI : Fact p.Prime := ⟨hp⟩
        q^e∣p-1 → ¬ q^(e+1)∣p-1 →
        ∀ γ α : (ZMod p)ˣ, orderOf γ=q → α∈Subgroup.zpowers γ →
        ∀ y : ℕ, 2≤y → y<p →
          let T := ⨆ β : (ZMod p)ˣ, if orderOf β=q^e then
            expectedTime attempt noOracles (attemptInput q e y β γ) +
            expectedTime attempt noOracles (attemptInput q e y β α) else 0
          ExpectedWithin solve [(p:ℤ),(q:ℤ),(y:ℤ),(γ.val.val:ℤ),(α.val.val:ℤ)]
            (DLSuccess γ α q) (K*T) storeC storeD := by sorry

end ANTLocal.Ch15.AlwaysSuccessfulSEDL
