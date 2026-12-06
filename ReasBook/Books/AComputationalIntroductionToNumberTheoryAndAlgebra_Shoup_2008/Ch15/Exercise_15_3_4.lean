/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFAlgebra
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
attribute [local instance] Classical.propDecidable

/-- All simplified-algorithm algebraic clauses, with a support depending only on the exponent vectors. -/
theorem sef_simplified_dependence_and_square_root {G : Type*} [CommGroup G]
    (k : ℕ) (π : Fin k → G) (alphas : Fin (k+1) → G)
    (rows : Fin (k+1) → Fin k → ℤ)
    (hrelations : ∀ i, (alphas i)^2 = ∏ j, (π j)^(rows i j)) :
    let J := sourceSEFKernelWitness (k+1) k rows
    let alpha := ∏ i ∈ J, alphas i
    let beta := ∏ j, (π j)^((∑ i ∈ J, rows i j)/2)
    J.Nonempty ∧ (∀ j, Even (∑ i ∈ J, rows i j)) ∧
      alpha^2 = ∏ j, (π j)^(∑ i ∈ J, rows i j) ∧ alpha^2 = beta^2 ∧ (alpha/beta)^2 = 1 := by sorry

/-- Gaussian elimination is an actual finite computation on the supplied integer rows, not a declared cost scalar. -/
theorem sef_dependence_actual_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (k : ℕ) (rows : Fin (k+1) → Fin k → ℤ),
      let input := (k : ℤ) :: (List.ofFn (fun i => List.ofFn (rows i))).flatten
      ∃ c : Fin (k+1) → Bool,
      (∃ i, c i = true) ∧ (∀ j, Even (∑ i, if c i then rows i j else 0)) ∧
      ANTLocal.IntRAM.ComputesWithin program input ((List.ofFn c).map (fun b => if b then 1 else 0))
        (K * ((ANTLocal.IntRAM.serialize input).length + 1)^e) C d := by sorry

/-- The simplified rejection experiment is kept distinct from the corrected delta-biased experiment. -/
def sourceSEFSimplifiedRootLaw (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y) : PMF (ZMod n)ˣ :=
  let k := (sourceSEFFactorBase y).card
  let p := AntStatements.Ch9.sourceAcceptedLaw (PMF.uniformOfFintype ((ZMod n)ˣ))
    {α | α^2 ∈ sourceSEFSmoothUnits n y} (by sorry)
  (sourceSEFProductLaw (k+1) (fun _ => p)).map (fun alphas =>
    let squares := fun i => (alphas i)^2
    let rows := fun i => sourceSEFExponents n y 1 (squares i)
    let J := sourceSEFKernelWitness (k+1) k rows
    (∏ i ∈ J, alphas i) / sourceSEFBeta n y (k+1) hvalid 1 squares J)

/-- The source's simplified algorithm also produces a uniform square root, even though its
square-source smoothness probability cannot be replaced by the interval probability. -/
theorem sef_simplified_root_law_uniform (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y) :
    sourceSEFSimplifiedRootLaw n y hvalid = PMF.uniformOfFinset (sourceSEFRootSet n) (by sorry) := by sorry

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 15.

























-/
