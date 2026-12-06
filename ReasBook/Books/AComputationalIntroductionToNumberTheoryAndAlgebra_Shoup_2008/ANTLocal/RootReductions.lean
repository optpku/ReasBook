/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Proposition_12_2_1_JacobiHom
public import Mathlib.Algebra.Group.Subgroup.Even
/-! Shared, explicit encodings and actual success probabilities for root
reductions. Average probabilities are uniform over the promised mathematical
domain. A root attempt returns [0] for failure or [1,r] for a checked root. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.RootReductions
open ANTLocal.IntRAM ANTLocal.RandomIntRAM
def Powers (n m : ℕ) := {α : (ZMod n)ˣ // ∃ β : (ZMod n)ˣ, β^m=α}
def RootOutput {n : ℕ} (m : ℕ) (α : (ZMod n)ˣ) (out : List ℤ) : Prop :=
  ∃ β : (ZMod n)ˣ, β^m=α ∧ out=[1,(β.val.val:ℤ)]
def AttemptOutput {n : ℕ} (m : ℕ) (α : (ZMod n)ˣ) (out : List ℤ) : Prop :=
  out=[0] ∨ RootOutput m α out
noncomputable def average {S : Type*} (f : S → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : S, (Nat.card S : ℝ≥0∞)⁻¹ * f x
noncomputable def rootSuccess (A : RandomIntRAM.Program) (n m : ℕ) : ℝ≥0∞ :=
  average (fun α : Powers n m => outcomeProbability A noOracles
    [(n:ℤ),(m:ℤ),(α.val.val.val:ℤ)] (RootOutput m α.val))
def AttemptPoly (A : RandomIntRAM.Program) : Prop :=
  ∃ C d storeC storeD : ℕ, 0 < C ∧ ∀ n m : ℕ, 0 < n → 0 < m →
    ∀ α : Powers n m,
      ExpectedWithin A [(n:ℤ),(m:ℤ),(α.val.val.val:ℤ)] (AttemptOutput m α.val)
        (C*((bitLength (n:ℤ)+bitLength (m:ℤ)):ℝ≥0∞)^d) storeC storeD
def CompleteFactorization (n : ℕ) (out : List ℤ) : Prop :=
  ∃ ps : List ℕ, (∀ p ∈ ps, p.Prime) ∧ ps.prod=n ∧ out=ps.map Int.ofNat
def JacobiKernel (n : ℕ) :=
  {α : (ZMod n)ˣ // jacobiSym (α.val.val:ℤ) n=1}
def SquareUnits (n : ℕ) := {α : (ZMod n)ˣ // IsSquare α}
def NonsquareJacobiUnits (n : ℕ) :=
  {α : (ZMod n)ˣ // jacobiSym (α.val.val:ℤ) n=1 ∧ ¬ IsSquare α}
noncomputable def distinguishingGap (n : ℕ) (f : (ZMod n)ˣ → ℝ≥0∞) : ℝ :=
  |(average (fun α : NonsquareJacobiUnits n => f α.val)).toReal -
    (average (fun α : SquareUnits n => f α.val)).toReal|
end ANTLocal.RootReductions
