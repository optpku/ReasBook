/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8

/-- Independent uniform low coefficients and an arbitrary secret source. -/
def shamirInputLaw {p k : ℕ} [Fact p.Prime] {U : Type*} [Fintype U]
    (secret : PMF U) : PMF ((Fin k → ZMod p) × U) :=
  PMF.ofFintype (fun o => (Fintype.card (Fin k → ZMod p) : ℝ≥0∞)⁻¹ * secret o.2) (by sorry)

/-- The k shares are polynomial evaluations, with the encoded secret as high coefficient. -/
def shamirCoalitionView {p k : ℕ} {U : Type*} (encode : U → ZMod p)
    (s : Fin k → ZMod p) (o : (Fin k → ZMod p) × U) : (Fin k → ZMod p) × U :=
  (fun i => (∑ j, o.1 j * s i ^ (j : ℕ)) + encode o.2 * s i ^ k, o.2)

/-- Any k distinct shares are jointly uniform and independent of the secret. -/
theorem shamir_coalition_distribution {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {U : Type*} [Fintype U] (secret : PMF U) (encode : U → ZMod p)
    (hencode : Function.Injective encode) (s : Fin k → ZMod p)
    (hs : Function.Injective s) :
    (shamirInputLaw (p := p) (k := k) secret).map (shamirCoalitionView encode s) =
      shamirInputLaw (p := p) (k := k) secret := by sorry

end AntStatements.Ch8
