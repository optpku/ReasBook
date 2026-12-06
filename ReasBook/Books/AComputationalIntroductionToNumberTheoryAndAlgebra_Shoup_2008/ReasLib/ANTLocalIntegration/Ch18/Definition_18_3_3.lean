/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_3_3
@[expose] public section

open Polynomial ANTLocal.Ch18
open scoped ENNReal
namespace AlgorithmMP
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Independent uniform coefficient vectors encode the s polynomials of degree below deg φ. -/
theorem lambdaPhi_coprimality_probability (φ : F[X]) (s : ℕ) :
    (PMF.uniformOfFintype (Fin s → Fin φ.natDegree → F)).toOuterMeasure
      {a | IsUnit (gcdFamily φ (List.ofFn fun i => boundedPolynomial (a i)))} =
    ENNReal.ofReal ((lambdaPhi φ s : ℚ) : ℝ) := by sorry

/-- Under these uniform projected polynomials, the probability of g=φ after s rounds is Λ. -/
theorem lambdaPhi_probability (φ : F[X]) (hφ : φ.Monic) (s : ℕ) :
    (PMF.uniformOfFintype (Fin s → Fin φ.natDegree → F)).toOuterMeasure
      {a | (List.ofFn fun i => projectedFactor φ (boundedPolynomial (a i))).foldl
        normalizedLCM 1 = φ} =
    ENNReal.ofReal ((lambdaPhi φ s : ℚ) : ℝ) := by sorry

theorem lambdaPhi_eq_lambdaDegreeLt (φ : F[X]) (s : ℕ) :
    lambdaDegree (F := F) φ.natDegree s ≤ lambdaPhi φ s :=
  lambdaPhi_ge_lambdaDegree φ s
end AlgorithmMP
