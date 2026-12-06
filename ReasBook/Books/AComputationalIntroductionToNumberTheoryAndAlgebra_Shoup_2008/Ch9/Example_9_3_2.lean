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

/-- View the uniform RN integer as its residue class; no additional random choice is used. -/
def sourceResidueDraw (m : ℕ) [NeZero m] : PMF (ZMod m) :=
  (PMF.uniformOfFintype (Fin m)).map (fun r => (r.val : ZMod m))

theorem residue_draw_uniform (m : ℕ) [NeZero m] :
    sourceResidueDraw m = PMF.uniformOfFintype (ZMod m) := by sorry

end AntStatements.Ch9
