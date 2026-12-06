/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.SourceBerlekampSampling
@[expose] public section
noncomputable section
open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace ANTLocal.Ch20.Berlekamp

/-- Uniform coefficients in an actual basis give the uniform Berlekamp element. -/
theorem berlekamp_basis_sample_uniform {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {r : ℕ} (hf : f.Monic)
    (b : Module.Basis (Fin r) F (fixedSubalgebra f)) :
    (sourceCoefficientLaw F r).map (sourceBasisSample b) = sourceUniformFixed f hf := by sorry

/-- These are genuine irreducible quotient coordinates, not coordinates in the chosen basis. -/
theorem berlekamp_irreducible_joint_uniform {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (g : Fin r → F[X])
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hd : Function.Injective g)
    (b : Module.Basis (Fin r) F (fixedSubalgebra (∏ i, g i))) :
    (sourceCoefficientLaw F r).map (sourceIrreducibleSample g hg b) =
      PMF.uniformOfFintype (Fin r → F) := by sorry

theorem berlekamp_irreducible_components_independent {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {r : ℕ} (g : Fin r → F[X])
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hd : Function.Injective g)
    (b : Module.Basis (Fin r) F (fixedSubalgebra (∏ i, g i))) :
    iIndepFun (fun i c => sourceIrreducibleSample g hg b c i)
      (sourceCoefficientLaw F r).toMeasure ∧
    ∀ i, (sourceCoefficientLaw F r).map (fun c => sourceIrreducibleSample g hg b c i) =
      PMF.uniformOfFintype F := by sorry

/-- The actual M_1 gcd always divides f. In characteristic two its exact split
probability is 1-2/2^r; in odd characteristic its zero and nonzero M_1 classes
have respective sizes (q-1)/2 and (q+1)/2. No equal-degree factor assumption is needed. -/
theorem berlekamp_basis_split_probability {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (hr : 2 ≤ r) (g : Fin r → F[X])
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hd : Function.Injective g)
    (b : Module.Basis (Fin r) F (fixedSubalgebra (∏ i, g i))) :
    let f := ∏ i, g i
    let hf : f.Monic := by sorry
    let split := sourceBasisSplit hf b
    let probability := sourceCoefficientProbability F r (fun c => split c ≠ 1 ∧ split c ≠ f)
    (∀ c, (split c).Monic ∧ split c ∣ f) ∧
    (ringChar F = 2 → probability = 1 - 2/(2:ℚ)^r ∧ 1/2 ≤ probability) ∧
    (ringChar F ≠ 2 →
      probability = 1 - (((Fintype.card F:ℚ)-1)/(2*Fintype.card F))^r -
        (((Fintype.card F:ℚ)+1)/(2*Fintype.card F))^r ∧
      4/9 ≤ probability) := by sorry

end ANTLocal.Ch20.Berlekamp

/-! Sampling the basis coefficients uniformly gives independent quotient coordinates. The splitting bounds are formalized separately for characteristic two and odd characteristic. See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 20.









-/

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF pp. 558–559.
































-/
