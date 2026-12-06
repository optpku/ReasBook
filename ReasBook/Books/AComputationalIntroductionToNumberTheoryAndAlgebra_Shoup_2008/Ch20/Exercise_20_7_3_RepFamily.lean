/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_3_FactorRootProduct

/-!
# The representative system `S := { rep(α_i) }` of Exercise 20.7.3

Reusable foundation for `Ch20/Exercise_20_7_3.lean` (pipeline label `Exercise 20.7.3`). The source
family `i ↦ rep(α_i)` and the set `S := { rep(α_i) : 0 ≤ i ≤ k - 1 }` are owned here so that both
the separating-set statement of Exercise 20.7.3 and the downstream deterministic factorization
algorithm can use them without importing the full item file.
-/

open Polynomial

public section

namespace FiniteFieldFactor

variable {F : Type} [Field F]

/-- The source's constants `c_{ki}`: for each factor `f_j`, the value of the representative
`rep(α_i)` at the root `ξ_j` of `f_j`. When `f_j = minpoly F ξ_j` with `ξ_j` the class of `ρ_j`,
this is `(rep(α_i)).eval ρ_j ∈ F`. -/
noncomputable def factorRootProductBase (q k : ℕ) (f : F[X]) (hf : f.Monic)
    (ξ : AdjoinRoot f) (κ : Type) (ρ : κ → F) : κ → Fin k → F :=
  fun j i ↦ (factorRootProductRep q k f hf ξ i).eval (ρ j)

/-- The source family `i ↦ rep(α_i)` of representatives of the coefficients of
`φ := ∏_{i < k} (Y - ξ ^ (q ^ i))`, with `ξ := AdjoinRoot.root f` and `rep` the remainder `%ₘ f`.
Its source-facing separating formulation is `exercise_20_7_3_isSeparatingSet`. -/
noncomputable def factorRootProductRepFamily (q k : ℕ) (f : F[X]) (hf : f.Monic) :
    Fin k → F[X] :=
  fun i ↦ factorRootProductRep q k f hf (AdjoinRoot.root f) i

end FiniteFieldFactor

end
