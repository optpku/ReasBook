/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_1

/-! # Exercise 4 3 3: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def incrementalCRT (n₁ n₂ a₁ a₂ : ℕ) : ℤ × ℕ :=
  let h := (((a₂ : ℤ) - a₁) * inverseMod n₂ (n₁ % n₂)) % (n₂ : ℤ)
  ((a₁ : ℤ) + n₁ * h, n₁ * n₂)

theorem incrementalCRT_correct (n₁ n₂ a₁ a₂ : ℕ) (ha₁ : a₁ < n₁) (ha₂ : a₂ < n₂)
    (hcop : Nat.Coprime n₁ n₂) :
    let out := incrementalCRT n₁ n₂ a₁ a₂
    out.2 = n₁ * n₂ ∧ 0 ≤ out.1 ∧ out.1 < out.2 ∧
      Int.ModEq n₁ out.1 a₁ ∧ Int.ModEq n₂ out.1 a₂ := by sorry

theorem incrementalCRT_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
    ∀ n₁ n₂ a₁ a₂ : ℕ, a₁ < n₁ → a₂ < n₂ → Nat.Coprime n₁ n₂ →
      ComputesWithin program [(n₁ : ℤ), (n₂ : ℤ), (a₁ : ℤ), (a₂ : ℤ)]
        [(incrementalCRT n₁ n₂ a₁ a₂).1, ((n₁ * n₂ : ℕ) : ℤ)]
        (K * (bitLength (n₁ * n₂) : ℝ) * (bitLength n₂ : ℝ)) C d := by sorry

end ANT.Ch4

end
