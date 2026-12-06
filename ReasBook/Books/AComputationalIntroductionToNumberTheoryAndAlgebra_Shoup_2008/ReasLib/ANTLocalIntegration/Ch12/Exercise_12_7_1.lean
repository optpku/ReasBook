/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RootReductions
/-! Amplifying a Jacobi-kernel quadratic-residuosity distinguisher. The
advantage is measured on the two actual uniform coset distributions, and
the final guarantee is pointwise for every promised input. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch12.QRDistinguisher
open ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.RootReductions
def Blum (n : ℕ) : Prop := ∃ p q : ℕ,
  p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ n=p*q
def DistinguisherPoly (A : RandomIntRAM.Program) : Prop :=
  ∃ C d storeC storeD : ℕ, 0<C ∧ ∀ n, Blum n → ∀ α : JacobiKernel n,
    ExpectedWithin A [(n:ℤ),(α.val.val.val:ℤ)] (fun out => out=[0] ∨ out=[1])
      (C*(bitLength (n:ℤ):ℝ≥0∞)^d) storeC storeD
noncomputable def advantage (A : RandomIntRAM.Program) (n : ℕ) : ℝ :=
  distinguishingGap n (fun α => outcomeProbability A noOracles
    [(n:ℤ),(α.val.val:ℤ)] (fun out => out=[1]))
theorem amplify (A : RandomIntRAM.Program) (hA : DistinguisherPoly A) :
    ∃ B : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ n, Blum n → ∀ α : JacobiKernel n,
        ExpectedWithin B [(n:ℤ),(α.val.val.val:ℤ)] (fun out => out=[0] ∨ out=[1])
          (C*(bitLength (n:ℤ):ℝ≥0∞)^d) storeC storeD ∧
        ((1/1000:ℝ) ≤ advantage A n →
          (999/1000:ℝ≥0∞) ≤ outcomeProbability B noOracles
            [(n:ℤ),(α.val.val.val:ℤ)]
            (fun out => (IsSquare α.val ∧ out=[1]) ∨ (¬ IsSquare α.val ∧ out=[0]))) := by
  classical
  sorry
end ANTLocal.Ch12.QRDistinguisher
