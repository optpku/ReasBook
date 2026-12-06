/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

def sourcePrimeFactorization (p : ℕ) (f : List (ℕ × ℕ)) : Prop :=
  (f.map Prod.fst).Nodup ∧ (∀ a ∈ f, a.1.Prime ∧ 0 < a.2) ∧
    p - 1 = (f.map (fun a => a.1 ^ a.2)).prod

def sourceFactorizationEncoding (f : List (ℕ × ℕ)) : List ℤ :=
  f.flatMap (fun a => [(a.1 : ℤ),(a.2 : ℤ)])

def sourceDLogResult (p : ℕ) [NeZero p] (γ α : (ZMod p)ˣ) (out : List ℤ) : Prop :=
  ∃ x : ℕ, x < p - 1 ∧ γ ^ x = α ∧ out = [(x : ℤ)]

def sourceSmallPrimes (p y : ℕ) : Finset ℕ := (p - 1).primeFactors.filter (fun q => q ≤ y)
def sourceSmallPrimePowerPart (p y : ℕ) : ℕ :=
  ∏ q ∈ sourceSmallPrimes p y, q ^ (p - 1).factorization q

def sourceDDHSet (p q : ℕ) [NeZero p] [NeZero q] (γ : (ZMod p)ˣ) :
    Finset ((ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) :=
  Finset.univ.image (fun ab : ZMod q × ZMod q =>
    (γ ^ ab.1.val, γ ^ ab.2.val, γ ^ (ab.1 * ab.2).val))

def sourceRandomTripleSet (p q : ℕ) [NeZero p] [NeZero q] (γ : (ZMod p)ˣ) :
    Finset ((ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) :=
  Finset.univ.image (fun abc : ZMod q × ZMod q × ZMod q =>
    (γ ^ abc.1.val, γ ^ abc.2.1.val, γ ^ abc.2.2.val))

def sourceTripleEncoding {p : ℕ} [NeZero p]
    (Γ : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) : List ℤ :=
  [((Γ.1 : ZMod p).val : ℤ), ((Γ.2.1 : ZMod p).val : ℤ), ((Γ.2.2 : ZMod p).val : ℤ)]

def sourceDDHInput (p q : ℕ) [NeZero p] (γ : (ZMod p)ˣ)
    (Γ : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) : List ℤ :=
  [(p : ℤ),(q : ℤ),((γ : ZMod p).val : ℤ)] ++ sourceTripleEncoding Γ

def sourceDecisionProbability (program : ANTLocal.RandomIntRAM.Program) (input : List ℤ) : ℝ :=
  (ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles input
    (fun out => out = [1])).toReal

def sourceDDHAdvantage (program : ANTLocal.RandomIntRAM.Program) (p q : ℕ)
    [NeZero p] [NeZero q] (γ : (ZMod p)ˣ) : ℝ :=
  |(∑ Γ ∈ sourceDDHSet p q γ, sourceDecisionProbability program (sourceDDHInput p q γ Γ)) /
      (sourceDDHSet p q γ).card -
    (∑ Γ ∈ sourceRandomTripleSet p q γ, sourceDecisionProbability program (sourceDDHInput p q γ Γ)) /
      (sourceRandomTripleSet p q γ).card|

end AntStatements.Ch11
