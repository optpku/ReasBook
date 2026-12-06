/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_7_JointLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Theorem 8.3.7: uniform tuples and independence of uniform coordinates

Source Theorem 8.10 of §8.3 (file label `Theorem 8.3.7`). For random variables
`X 1, …, X n` with finite value sets `S 1, …, S n`, the tuple `(X 1, …, X n)` is uniformly
distributed over `S 1 × ⋯ × S n` if and only if the family is mutually independent and every
coordinate is uniformly distributed over its value set.

The tuple is the dependent product `∀ i, S i`, its law is `ProbabilityTheory.familyFinLaw μ X`, and
the uniform law on that product is `ProbabilityTheory.uniformPI S`. The source's "uniformly
distributed over `S i`" is `HasLaw (X i) (PMF.uniformOfFintype (S i)).toMeasure μ`, and mutual
independence is mathlib's `ProbabilityTheory.iIndepFun`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

universe u v

variable {n : ℕ} {Ω : Type u} {S : Fin n → Type v}
  [MeasurableSpace Ω] [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] {X : ∀ i, Ω → S i} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Theorem 8.3.7 (1) (source Theorem 8.10): for random variables `X i : Ω → S i` with finite
nonempty value sets `S i`, the following are equivalent:

(i) the tuple `fun ω i ↦ X i ω` is uniformly distributed over `∀ i, S i`, i.e.
`HasLaw (fun ω i ↦ X i ω) (@uniformPI n S _ _ _) μ`;

(ii) the family `X` is mutually independent, `iIndepFun X μ`, and each `X i` is uniformly
distributed over `S i`, i.e. `HasLaw (X i) (PMF.uniformOfFintype (S i)).toMeasure μ`.

Measurability of each `X i` is the source's random-variable condition. -/
theorem uniform_iff_iIndepFun_uniform (hmX : ∀ i, Measurable (X i)) :
    HasLaw (fun ω i ↦ X i ω) (@uniformPI n S _ _ _) μ ↔
      iIndepFun X μ ∧
        ∀ i, HasLaw (X i) (PMF.uniformOfFintype (S i)).toMeasure μ := by
  have tupleMeas : Measurable (fun ω i ↦ X i ω) := measurable_pi_lambda _ hmX
  have fact := iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmX i).aemeasurable)
    (μ := μ)
  constructor
  · intro law
    have marginal (i : Fin n) :
        μ.map (X i) = (PMF.uniformOfFintype (S i)).toMeasure := by
      rw [← marginal_uniformPI i, ← law.map_eq, Measure.map_map (measurable_pi_apply i) tupleMeas]
      rfl
    refine ⟨fact.2 (law.map_eq.trans ?_), fun i => ⟨(hmX i).aemeasurable, marginal i⟩⟩
    exact congrArg Measure.pi (funext fun i => (marginal i).symm)
  · rintro ⟨indep, laws⟩
    refine ⟨tupleMeas.aemeasurable, (fact.1 indep).trans ?_⟩
    exact congrArg Measure.pi (funext fun i => (laws i).map_eq)

/-- Theorem 8.3.7 (1) (source Theorem 8.10), `(ii) ⇒ (i)`: if the finite family is mutually
independent and every coordinate `X i` is uniformly distributed over `S i`, then the tuple is
uniformly distributed over `∀ i, S i`. -/
theorem uniform_of_iIndepFun_uniform (hmX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hunif : ∀ i, HasLaw (X i) (PMF.uniformOfFintype (S i)).toMeasure μ) :
    HasLaw (fun ω i ↦ X i ω) (@uniformPI n S _ _ _) μ :=
  (uniform_iff_iIndepFun_uniform hmX).2 ⟨hindep, hunif⟩

/-- Theorem 8.3.7 (2) (source Theorem 8.10), `(i) ⇒ (ii)`: if the tuple is uniformly distributed
over `∀ i, S i`, then the family is mutually independent and every coordinate `X i` is uniformly
distributed over `S i`. -/
theorem iIndepFun_uniform_of_uniform (hmX : ∀ i, Measurable (X i))
    (huniform : HasLaw (fun ω i ↦ X i ω) (@uniformPI n S _ _ _) μ) :
    iIndepFun X μ ∧ ∀ i, HasLaw (X i) (PMF.uniformOfFintype (S i)).toMeasure μ :=
  (uniform_iff_iIndepFun_uniform hmX).1 huniform

end ProbabilityTheory

#check @ProbabilityTheory.uniform_iff_iIndepFun_uniform
#check @ProbabilityTheory.familyFinLaw
#check @ProbabilityTheory.uniformPI
#check @ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
