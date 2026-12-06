/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RootReductions
/-! Deterministic polynomial-time equivalence, with explicit oracle calls
and their request/response costs. The two oracles are promised only on the
valid prime / nonzero-square inputs specified in the source. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.SqrtNonresidue
open ANTLocal.IntRAM ANTLocal.RandomIntRAM
def ValidRootOracle (O : Oracles) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ α : (ZMod p)ˣ, IsSquare α →
    ∃ β : (ZMod p)ˣ, β^2=α ∧
      O 0 (serialize [(p:ℤ),(α.val.val:ℤ)]) = serialize [(β.val.val:ℤ)]
def ValidNonresidueOracle (O : Oracles) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ γ : (ZMod p)ˣ, ¬ IsSquare γ ∧
    O 0 (serialize [(p:ℤ)])=serialize [(γ.val.val:ℤ)]
def Deterministic (code : RandomIntRAM.Program) : Prop :=
  ∀ dest, Instr.bit dest ∉ code
theorem root_from_nonresidue :
    ∃ code : RandomIntRAM.Program, Deterministic code ∧
      ∃ C d storeC storeD : ℕ, 0<C ∧ ∀ O, ValidNonresidueOracle O →
        ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ α : (ZMod p)ˣ, IsSquare α →
          ExpectedOracleWithin code O [(p:ℤ),(α.val.val:ℤ)]
            (fun out => ∃ β : (ZMod p)ˣ, β^2=α ∧ out=[(β.val.val:ℤ)])
            (C*(bitLength (p:ℤ):ℝ≥0∞)^d) storeC storeD := by sorry
theorem nonresidue_from_root :
    ∃ code : RandomIntRAM.Program, Deterministic code ∧
      ∃ C d storeC storeD : ℕ, 0<C ∧ ∀ O, ValidRootOracle O →
        ∀ p : ℕ, p.Prime → p ≠ 2 →
          ExpectedOracleWithin code O [(p:ℤ)]
            (fun out => ∃ γ : (ZMod p)ˣ, ¬ IsSquare γ ∧ out=[(γ.val.val:ℤ)])
            (C*(bitLength (p:ℤ):ℝ≥0∞)^d) storeC storeD := by sorry
end ANTLocal.Ch12.SqrtNonresidue
