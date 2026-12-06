/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_8_AlmostStronglyUniversal

/-!
# Exercise 8.7.9 — fooling an ε-almost strongly universal authentication scheme

The source states this as Exercise 8.55: if an `ε`-almost strongly universal family of hash
functions is used in Example 8.35, then Bob gets fooled with probability at most `ε`.

The objects are those of Example 8.35 as recorded by `HashFamily.foolsBobMass`: the key `H` is
uniform over the finite key set `R` of `Φ : R → S → T`, the message `X` has law `μ : PMF S` and is
independent of `H`, and the deterministic adversary replaces the observed pair `(s, t)` by
`(f s t, g s t)`. The fooling probability is the double sum
`∑ s, ∑ t, μ s · |T|⁻¹ · keyMass Φ f g s t`, where the conditional key mass of the `(s, t)` fiber is
controlled by the uniform-marginal and strong-universality clauses of `IsAlmostStronglyUniversal`.
-/

open HashFamily
open scoped BigOperators ENNReal

public section

universe u v w

namespace HashFamily

variable {R : Type u} {S : Type v} {T : Type w}
variable [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]
variable [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq S] [DecidableEq R]

/-- Exercise 8.7.9: if `Φ : R → S → T` is an `ε`-almost strongly universal family of hash
functions, then the Example 8.35 message authentication scheme — a key `H` uniform over `R`, a
message law `μ : PMF S` independent of `H`, and any deterministic adversary `(f, g)` — fools Bob
with probability at most `ε`, i.e. `foolsBobMassOf Φ f g μ ≤ ENNReal.ofReal (ε : ℝ)`. -/
theorem foolsBobMass_le_of_isAlmostStronglyUniversal (Φ : R → S → T) (f : S → T → S)
    (g : S → T → T) (μ : PMF S) (ε : ℚ) (hStrong : IsAlmostStronglyUniversal Φ ε) :
    foolsBobMassOf Φ f g μ ≤ ENNReal.ofReal (ε : ℝ) :=
  sorry

end HashFamily

end
