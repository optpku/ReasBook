/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.SEDL
open ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.SmoothRelations
def input {p : ℕ} (q y : ℕ) (γ α : (ZMod p)ˣ) : List ℤ :=
  [(p:ℤ),(q:ℤ),(y:ℤ),(γ.val.val:ℤ),(α.val.val:ℤ)]
def smoothnessChoice (p : ℕ) : ℕ :=
  Nat.floor (Real.exp ((1/Real.sqrt 2)*subexpScale p))
def SubexponentialParameter (Y : ℕ → ℕ) (lam : ℝ) : Prop :=
  0<lam ∧ lam<1 ∧ ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n →
    Real.exp (Real.rpow (Real.log n) (lam-ε)) ≤ Y n ∧
    (Y n:ℝ) ≤ Real.exp (Real.rpow (Real.log n) (lam+ε))
/-- An implementation contract about actual finite executions; the time
bound is not stored as a free field and no target output is assumed as an
input. Trial division, Gaussian elimination and prime precomputation are
included in the source's polynomial factor. -/
def Implements (code : RandomIntRAM.Program) : Prop :=
  ∃ C d storeC storeD : ℕ, 0<C ∧
    ∀ p q : ℕ, ∀ hp : p.Prime, ∀ hq : q.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      letI : Fact q.Prime := ⟨hq⟩
      q∣p-1 → ¬ q^2∣p-1 →
      ∀ γ α : (ZMod p)ˣ, orderOf γ=q → α∈Subgroup.zpowers γ →
      ∀ y : ℕ, 2≤y → y<p →
        let k := (primeBase y).card
        ExpectedWithin code (input q y γ α) (DLAttempt γ α q)
          (C*((k:ℝ≥0∞)^2/(smoothDensity (p-1) y)+(k:ℝ≥0∞)^3)*
            (bitLength (p:ℤ):ℝ≥0∞)^d) storeC storeD ∧
        outcomeProbability code noOracles (input q y γ α) (fun out => out=[0])=
          (q:ℝ≥0∞)⁻¹
end ANTLocal.SEDL
