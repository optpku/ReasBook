/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

@[expose] public section
noncomputable section
open scoped ENNReal
namespace AntStatements.Ch9
open ANTLocal
attribute [local instance] Classical.propDecidable

abbrev BitString := List Bool
abbrev BitLanguage := Set BitString

def sourceBitStringEncoding (xs : BitString) : List ℤ :=
  xs.map (fun b => if b then 1 else 0)

def sourceAcceptProbability (p : RandomIntRAM.Program) (x : BitString) : ℝ≥0∞ :=
  RandomIntRAM.outcomeProbability p RandomIntRAM.noOracles (sourceBitStringEncoding x) (· = [1])

def sourceLanguageError (p : RandomIntRAM.Program) (L : BitLanguage) (x : BitString) : ℝ≥0∞ :=
  RandomIntRAM.outcomeProbability p RandomIntRAM.noOracles (sourceBitStringEncoding x)
    (· = [if x ∈ L then 0 else 1])

def sourceBooleanOutput (p : RandomIntRAM.Program) : Prop :=
  ∀ x : BitString, RandomIntRAM.outcomeProbability p RandomIntRAM.noOracles
    (sourceBitStringEncoding x) (fun out => out = [0] ∨ out = [1]) = 1

def sourceExpectedBooleanTime (p : RandomIntRAM.Program) : Prop :=
  RandomIntRAM.NoOracle p ∧ sourceBooleanOutput p ∧
  ∃ C d a b c : ℕ, 0 < C ∧ ∀ x : BitString,
    RandomIntRAM.StoreBound p RandomIntRAM.noOracles (sourceBitStringEncoding x) C d ∧
    RandomIntRAM.expectedTime p RandomIntRAM.noOracles (sourceBitStringEncoding x) ≤
      (a : ℝ≥0∞) * x.length ^ b + c

def sourceStrictBooleanTime (p : RandomIntRAM.Program) : Prop :=
  RandomIntRAM.NoOracle p ∧ sourceBooleanOutput p ∧
  ∃ C d a b c : ℕ, 0 < C ∧ ∀ x : BitString,
    RandomIntRAM.StoreBound p RandomIntRAM.noOracles (sourceBitStringEncoding x) C d ∧
    ∀ s, s ∈ (RandomIntRAM.run p RandomIntRAM.noOracles
      (sourceBitStringEncoding x) (a * x.length ^ b + c)).support → s.status = .done

def sourceLasVegas (p : RandomIntRAM.Program) (L : BitLanguage) : Prop :=
  sourceExpectedBooleanTime p ∧ ∀ x, sourceLanguageError p L x = 0

def sourceMonteCarlo (p : RandomIntRAM.Program) (L : BitLanguage) : Prop :=
  sourceExpectedBooleanTime p ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧
    (∀ x ∈ L, δ ≤ sourceAcceptProbability p x) ∧
    (∀ x ∉ L, sourceAcceptProbability p x = 0)

def sourceAtlanticCity (p : RandomIntRAM.Program) (L : BitLanguage) : Prop :=
  sourceExpectedBooleanTime p ∧ ∃ ε : ℝ≥0∞, ε < 1 / 2 ∧
    ∀ x, sourceLanguageError p L x ≤ ε

def sourceDeterministicLanguage (L : BitLanguage) : Prop :=
  ∃ p : IntRAM.Program, ∃ C d a b c : ℕ, 0 < C ∧ ∀ x : BitString,
    IntRAM.ComputesWithin p (sourceBitStringEncoding x) [if x ∈ L then 1 else 0]
      ((a : ℝ) * x.length ^ b + c) C d

end AntStatements.Ch9
