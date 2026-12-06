/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_3_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
@[expose] public section
open Polynomial
open scoped ENNReal
namespace ANTLocal.Ch18.MPProcess
structure State (F : Type*) [Field F] where
  polynomial : F[X]
  stopped : Bool
noncomputable def firstCombination {F : Type*} [Field F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (g : F[X]) : Fin ell → F :=
  fun j ↦ ∑ i ∈ Finset.range (g.natDegree+1), g.coeff i*s i j
/-- One actual MP iteration: a fresh uniform coordinate projection, its exact
projected recurrence polynomial, normalized lcm update, then the source zero-test.
This process models loop iterations, not the field cost of the subroutines. -/
noncomputable def step {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (state : State F) : PMF (State F) := by
  classical
  exact if state.stopped then PMF.pure state else
    (PMF.uniformOfFintype (Fin ell → F)).map (fun pi ↦
      let projected := sequenceMinpoly (F := F) (fun n ↦ ∑ j, pi j*s n j)
      let g := normalizedLCM state.polynomial projected
      ⟨g,decide (firstCombination s g=0)⟩)
noncomputable def run {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) : ℕ → PMF (State F)
  | 0 => PMF.pure ⟨1,false⟩
  | n+1 => (run s n).bind (step s)
noncomputable def tailProbability {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' state : State F, if state.stopped then 0 else run s n state
noncomputable def expectedIterations {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) : ℝ≥0∞ := ∑' n : ℕ, tailProbability s n
end ANTLocal.Ch18.MPProcess
