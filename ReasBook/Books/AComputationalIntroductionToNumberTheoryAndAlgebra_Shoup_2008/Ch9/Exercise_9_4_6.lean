/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

def sourceResampleRow {S T : Type*} [Fintype T] [Nonempty T] (f : S → T → ℤ)
    (x : S) (y : T) : PMF (T × ℕ) :=
  if h : f x y = 0 then PMF.pure (y, 0) else
    let A := Finset.univ.filter (fun t => f x t ≠ 0)
    let p := (A.card : ℝ) / Fintype.card T
    (sourceGeometric p (by sorry) (by sorry)).bind fun n =>
      (PMF.uniformOfFinset A (by sorry)).map (fun t => (t, n + 1))

/-- The while loop is in the else branch; a zero original value is retained without entering it. -/
def sourceResamplingLaw {S T : Type*} [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (f : S → T → ℤ) : PMF (S × T × T × ℕ) :=
  (PMF.uniformOfFintype S).bind fun x => (PMF.uniformOfFintype T).bind fun y =>
    (sourceResampleRow f x y).map (fun o => (x, y, o.1, o.2))

def sourceResamplingWithoutWhile {S T : Type*}
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (f : S → T → ℤ) : PMF (S × T × T) :=
  (PMF.uniformOfFintype S).bind fun x => (PMF.uniformOfFintype T).bind fun y =>
    if f x y = 0 then PMF.pure (x,y,y) else
      (PMF.uniformOfFintype T).map (fun y' => (x,y,y'))

/-- Parts(a),(b): the actual resampling law preserves the uniform pair and uses at most one marked evaluation in expectation. -/
theorem resampling_preserves_distribution {S T : Type*}
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (f : S → T → ℤ) (hf : ∀ x y, f x y = -1 ∨ f x y = 0 ∨ f x y = 1) :
    ((sourceResamplingLaw f).map (fun o => (o.1,o.2.2.1))) = PMF.uniformOfFintype (S × T) ∧
    (∫⁻ o, (o.2.2.2 : ℝ≥0∞) ∂(sourceResamplingLaw f).toMeasure) ≤ 1 := by sorry

/-- Three positive sparse rows and one dense negative row supply the requested strict counterexample. -/
def sourceResamplingCounterexample (s : Fin 4) (t : Fin 3) : ℤ :=
  if s.val < 3 then if t.val = 0 then 1 else 0 else if t.val = 2 then 1 else -1

/-- Part(c): removing the marked while line changes the mean from1/6 to0. -/
theorem resampling_without_while_counterexample :
    (∀ s t, sourceResamplingCounterexample s t = -1 ∨
      sourceResamplingCounterexample s t = 0 ∨ sourceResamplingCounterexample s t = 1) ∧
    (∑ o : Fin 4 × Fin 3, (sourceResamplingCounterexample o.1 o.2 : ℝ)) / 12 = 1 / 6 ∧
    (∑ o : Fin 4 × Fin 3 × Fin 3,
      ((sourceResamplingWithoutWhile sourceResamplingCounterexample) o).toReal *
        (sourceResamplingCounterexample o.1 o.2.2 : ℝ)) = 0 := by sorry
end AntStatements.Ch9
