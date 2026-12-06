/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFProgramSpecification
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
attribute [local instance] Classical.propDecidable

def sourceSEFMultiGamma (n y ell : ℕ) [NeZero n] (hvalid : SourceSEFValid n y)
    (select : (Fin ((sourceSEFFactorBase y).card+1+ell) →
      Fin ((sourceSEFFactorBase y).card+1) → ℤ) →
      Fin ell → Fin ((sourceSEFFactorBase y).card+1+ell) → Bool)
    (o : SourceSEFTrace n y ((sourceSEFFactorBase y).card+1+ell)) : Fin ell → (ZMod n)ˣ :=
  fun j =>
    let squares := fun i => (o.2.1 i)^2
    let rows := fun i => sourceSEFRow n y o.1.val (squares i)
    let J := Finset.univ.filter (fun i => select rows j i = true)
    (∏ i ∈ J, o.2.1 i) /
      sourceSEFBeta n y ((sourceSEFFactorBase y).card+1+ell) hvalid o.1.val squares J

end AntStatements.Ch15
