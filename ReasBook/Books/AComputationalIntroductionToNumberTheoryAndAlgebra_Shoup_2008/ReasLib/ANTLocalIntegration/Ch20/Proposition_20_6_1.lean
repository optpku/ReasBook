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

/-- The source's g_i are the actual canonical representatives of the supplied basis. -/
theorem berlekamp_common_polynomial_represents_sample {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {r : ℕ} (hf : f.Monic) (hp : 0 < f.natDegree)
    (b : Module.Basis (Fin r) F (fixedSubalgebra f)) :
    (∀ i, (sourceBasisRepresentative hf b i).degree < f.degree ∧
      AdjoinRoot.mk f (sourceBasisRepresentative hf b i) = (b i : AdjoinRoot f)) ∧
    (∀ c, AdjoinRoot.mk f (sourceBasisPolynomial hf b c) =
      (sourceBasisSample b c : AdjoinRoot f)) ∧
    (sourceCoefficientLaw F r).map (sourceBasisSample b) = sourceUniformFixed f hf := by sorry

/-- One coefficient draw produces a genuine product of uniform laws on all current
factor Berlekamp algebras. Every component is [sum c_i rep(beta_i)]_(h_j). -/
theorem berlekamp_partial_factors_joint_uniform {F : Type*} [Field F] [Fintype F]
    {κ : Type*} [Fintype κ] {f : F[X]} {r : ℕ}
    (hf : f.Monic) (hs : Squarefree f) (hp : 0 < f.natDegree)
    (b : Module.Basis (Fin r) F (fixedSubalgebra f))
    (h : κ → F[X]) (hh : ∀ i, (h i).Monic ∧ 0 < (h i).natDegree)
    (hc : Pairwise (fun i j => IsCoprime (h i) (h j))) (hprod : ∏ i, h i = f) :
    (sourceCoefficientLaw F r).map (sourcePartialFamily hf b h hprod) =
      sourceDependentProductLaw (fun i => sourceUniformFixed (h i) (hh i).1) := by sorry

/-- Membership and marginal uniformity refer to the actual quotient polynomial. -/
theorem berlekamp_partial_factor_marginal_uniform {F : Type*} [Field F] [Fintype F]
    {κ : Type*} [Fintype κ] {f : F[X]} {r : ℕ}
    (hf : f.Monic) (hs : Squarefree f) (hp : 0 < f.natDegree)
    (b : Module.Basis (Fin r) F (fixedSubalgebra f))
    (h : κ → F[X]) (hh : ∀ i, (h i).Monic ∧ 0 < (h i).natDegree)
    (hc : Pairwise (fun i j => IsCoprime (h i) (h j))) (hprod : ∏ i, h i = f) (j : κ) :
    (∀ c, (sourcePartialFamily hf b h hprod c j : AdjoinRoot (h j)) =
      AdjoinRoot.mk (h j) (sourceBasisPolynomial hf b c)) ∧
    (sourceCoefficientLaw F r).map (fun c => sourcePartialFamily hf b h hprod c j) =
      sourceUniformFixed (h j) (hh j).1 := by sorry

theorem berlekamp_partial_factors_independent {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {κ : Type*} [Fintype κ] {f : F[X]} {r : ℕ}
    (hf : f.Monic) (hs : Squarefree f) (hp : 0 < f.natDegree)
    (b : Module.Basis (Fin r) F (fixedSubalgebra f))
    (h : κ → F[X]) (hh : ∀ i, (h i).Monic ∧ 0 < (h i).natDegree)
    (hc : Pairwise (fun i j => IsCoprime (h i) (h j))) (hprod : ∏ i, h i = f)
    [∀ i, MeasurableSpace (fixedSubalgebra (h i))]
    [∀ i, MeasurableSingletonClass (fixedSubalgebra (h i))] :
    iIndepFun (fun i c => sourcePartialFamily hf b h hprod c i)
      (sourceCoefficientLaw F r).toMeasure := by sorry

end ANTLocal.Ch20.Berlekamp

/-! A single random basis combination supplies independent samples in the Berlekamp algebras of all current factors, using the Chinese remainder decomposition. See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 559.

-/

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 559.


















-/
