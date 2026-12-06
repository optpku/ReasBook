/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RootReductions
/-! Reduction of discrete logarithm to the upper-half bit. The oracle is
required on every generator/unit input, not just the given instance. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.HalfLog
open ANTLocal.IntRAM ANTLocal.RandomIntRAM
def Generator {p : ℕ} (γ : (ZMod p)ˣ) : Prop := orderOf γ=p-1
def UpperHalfOracle (O : Oracles) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ γ : (ZMod p)ˣ, Generator γ →
    ∀ e : ℕ, e<p-1 →
      O 0 (serialize [(p:ℤ),(γ.val.val:ℤ),((γ^e).val.val:ℤ)]) =
        serialize [if (p-1)/2 ≤ e then 1 else 0]
theorem discrete_log_reduction :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ O, UpperHalfOracle O → ∀ p : ℕ, p.Prime → p ≠ 2 →
        ∀ γ : (ZMod p)ˣ, Generator γ → ∀ α : (ZMod p)ˣ,
          ExpectedOracleWithin code O [(p:ℤ),(γ.val.val:ℤ),(α.val.val:ℤ)]
            (fun out => ∃ e : ℕ, e<p-1 ∧ γ^e=α ∧ out=[(e:ℤ)])
            (C*(bitLength (p:ℤ):ℝ≥0∞)^d) storeC storeD := by sorry
end ANTLocal.Ch12.HalfLog
