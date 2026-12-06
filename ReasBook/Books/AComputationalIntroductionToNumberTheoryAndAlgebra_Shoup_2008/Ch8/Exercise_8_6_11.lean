/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Algebra.Field.ZMod
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceAffineHash
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
local instance (n k : ℕ) : MeasurableSpace (Equiv.Perm (Fin n) × {J : Finset (Fin n) // J.card = k}) := ⊤
local instance (n k : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin n) × {J : Finset (Fin n) // J.card = k}) := ⟨by intro; trivial⟩
attribute [local instance] Classical.propDecidable

/-- The subset choice in the source experiment. -/
abbrev SourceKSubsets (n k : ℕ) := {J : Finset (Fin n) // J.card = k}

theorem source_k_subsets_nonempty (k n : ℕ) (hk : 0 < k) (hn : n = k ^ 2 - k + 1) :
    Nonempty (SourceKSubsets n k) := by sorry

def sourceForcedCollisionLaw (k n : ℕ) (hk : 0 < k) (hn : n = k ^ 2 - k + 1) :
    PMF (Equiv.Perm (Fin n) × SourceKSubsets n k) := by
  letI := source_k_subsets_nonempty k n hk hn
  exact PMF.uniformOfFintype _

/-- Arbitrary source maps f_J work; no shared injection or impossible avoidance condition is imposed. -/
theorem forced_large_load_pairwise_independent (k n : ℕ) [NeZero n]
    (hk : 0 < k) (hn : n = k ^ 2 - k + 1) (s₀ : Fin n)
    (f : SourceKSubsets n k → Fin n → Fin n)
    (hbase : ∀ J i, i ∈ J.val → f J i = s₀)
    (hoff : ∀ J i, i ∉ J.val → f J i ≠ s₀)
    (hinj : ∀ J, Set.InjOn (f J) (↑J.val : Set (Fin n))ᶜ) :
    let μ := (sourceForcedCollisionLaw k n hk hn).toMeasure
    let X := fun i (o : Equiv.Perm (Fin n) × SourceKSubsets n k) => o.1 (f o.2 i)
    (∀ i t, μ.real {o | X i o = t} = 1 / n) ∧
    (∀ i j, i ≠ j → IndepFun (X i) (X j) μ) ∧
    (∀ o, ∃ t, Real.sqrt n ≤ ((Finset.univ.filter (fun i => X i o = t)).card : ℝ)) := by sorry

end AntStatements.Ch8
