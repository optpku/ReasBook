/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_12_Evaluation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_7_Assignment
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_7_JointLaw
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Uniform

/-!
# Example 8.3.12: `k`-wise independent polynomial evaluations

For a positive integer `k`, let `H 0, …, H (k - 1)` be a mutually independent family of random
variables, each uniformly distributed over a finite field `F` of cardinality `p`, so that the
coefficient vector `H` is uniform on `F ^ k`. Writing `ρ_s(H) = ∑ i, H i * s ^ (i : ℕ)` for the
evaluation of the random coefficient polynomial at `s` (owned by `ProbabilityTheory.evalAt` and
`ProbabilityTheory.evaluateFamily`), the family `{ρ_s(H)}_{s ∈ F}` is `k`-wise independent, each
member `ρ_s(H)` is uniform on `F`, and for distinct `s 1, …, s k` the tuple
`(ρ_{s_1}(H), …, ρ_{s_k}(H))` is uniform on `F ^ k`.

The source first states this for `F = ZMod p` and then notes that `ZMod p` may be replaced by an
arbitrary finite field; the entries below are stated for a general finite field `F` with
`p = Nat.card F`. The tuple is the function type `Fin k → F` with the uniform product law
`ProbabilityTheory.uniformPI`, and `k`-wise independence is the project owner
`ProbabilityTheory.KWiseIndep`.
-/

open MeasureTheory ProbabilityTheory

open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {F : Type v} [MeasurableSpace Ω] [Field F] [Finite F]
  [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F] {k : ℕ} {μ : Measure Ω}

/-- Example 8.3.12 (1): for a positive integer `k`, let the coefficient vector `H : Fin k → Ω → F`
of a finite field `F` be uniformly distributed, i.e. `HasLaw (fun ω i ↦ H i ω) uniformPI μ`. Then
for every injective family of distinct points `ι : Fin k ↪ F`, the tuple
`W = (ρ_{ι 1}(H), …, ρ_{ι k}(H))` is uniformly distributed over `F ^ k`. -/
theorem example_8_3_12_uniform_evalFamily (hk : 0 < k) [IsProbabilityMeasure μ]
    (H : Fin k → Ω → F) (hH : ∀ i, Measurable (H i))
    (huniform : HasLaw (fun ω i ↦ H i ω) (@uniformPI k (fun _ : Fin k ↦ F) _ _ _) μ)
    (ι : Fin k ↪ F) :
    HasLaw (fun ω j ↦ evaluateFamily H (ι j) ω) (@uniformPI k (fun _ : Fin k ↦ F) _ _ _) μ := sorry

/-- Example 8.3.12 (2): for a positive integer `k`, let the mutually independent family
`H : Fin k → Ω → F` of uniformly distributed random variables on a finite field `F` be given.
Then the family `{ρ_s(H)}_{s ∈ F}` of polynomial evaluations is `k`-wise independent; the
source's side condition `p ≥ k` on the finite-field cardinality `p = Nat.card F` is the
explicit hypothesis `k ≤ Nat.card F`. -/
theorem example_8_3_12_KWiseIndep_evalFamily (hk : 0 < k) (hcard : k ≤ Nat.card F)
    [IsProbabilityMeasure μ]
    (H : Fin k → Ω → F) (hH : ∀ i, Measurable (H i))
    (huniform : HasLaw (fun ω i ↦ H i ω) (@uniformPI k (fun _ : Fin k ↦ F) _ _ _) μ) :
    KWiseIndep (evaluateFamily H) k μ := sorry

/-- Example 8.3.12 (3): each individual `ρ_s(H)` of the family is uniformly distributed over `F`.
This is the source's "each individual `ρ_s(H)` uniformly distributed over `Z_p`" claim, for a
general finite field `F`; the source's side condition `p ≥ k` on the finite-field cardinality
`p = Nat.card F` is the explicit hypothesis `k ≤ Nat.card F`. -/
theorem example_8_3_12_uniform_marginal_evalFamily (hk : 0 < k) (hcard : k ≤ Nat.card F)
    [IsProbabilityMeasure μ]
    (H : Fin k → Ω → F) (hH : ∀ i, Measurable (H i))
    (huniform : HasLaw (fun ω i ↦ H i ω) (@uniformPI k (fun _ : Fin k ↦ F) _ _ _) μ) (s : F) :
    HasLaw (evaluateFamily H s) (PMF.uniformOfFintype F).toMeasure μ := sorry

end ProbabilityTheory

#check @ProbabilityTheory.evalAt
#check @ProbabilityTheory.evaluateFamily
#check @ProbabilityTheory.evalTuple
#check @ProbabilityTheory.evalAt_eval
#check @ProbabilityTheory.evaluateFamily_apply
#check @ProbabilityTheory.evalTuple_apply
#check @ProbabilityTheory.example_8_3_12_uniform_evalFamily
#check @ProbabilityTheory.example_8_3_12_KWiseIndep_evalFamily
#check @ProbabilityTheory.example_8_3_12_uniform_marginal_evalFamily
