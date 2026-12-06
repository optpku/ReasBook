/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

def sourceOrbit {S : Type*} (f : S → S) (s₀ : S) (n : ℕ) : S := f^[n] s₀

def sourceFirstRepeat {S : Type*} (f : S → S) (s₀ : S) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∃ i < n, sourceOrbit f s₀ n = sourceOrbit f s₀ i}

/-- The source conditioning event prescribes X1,...,Xi, with X0 fixed separately. -/
def sourceOrbitPrefix {S : Type*} (s₀ : S) {i : ℕ} (s : Fin i → S) : Set (S → S) :=
  {f | ∀ j : Fin i, sourceOrbit f s₀ (j.val + 1) = s j}

theorem first_repeat_spec {S : Type*} [Fintype S] (f : S → S) (s₀ : S) :
    0 < sourceFirstRepeat f s₀ ∧ sourceFirstRepeat f s₀ ≤ Fintype.card S ∧
    (∀ n, 1 ≤ n → (n ≤ sourceFirstRepeat f s₀ ↔
      Function.Injective (fun j : Fin n => sourceOrbit f s₀ j.val))) := by sorry

end AntStatements.Ch8
