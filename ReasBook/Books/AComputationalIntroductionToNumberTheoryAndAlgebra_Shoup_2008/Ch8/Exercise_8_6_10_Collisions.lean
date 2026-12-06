/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_6_1_Independence
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Data.Finset.Sigma

/-!
# Collision indicators and the collision count of a finite family

The data owners behind Exercise 8.6.10 (the book's Exercise 8.43). For a finite index type `I`, a
finite value type `S` and a family `X : I → Ω → S` of random variables, the source defines the
indicator `C (i, j) := 1` of the event `X i = X j`, the set
`K = {(i, j) : i < j}` of increasing index pairs, and the collision count
`Z = ∑_{(i, j) ∈ K} C (i, j)`, i.e. the number of collision pairs.

The event family, the increasing-pair index set and the count are concrete data computed from `X`;
they are stated here for the unbundled family rather than inside any balls-and-bins structure so
that the count pairs canonically with mathlib's `ProbabilityTheory.variance`. The indicator
`C (i, j)` is written as `Set.indicator` of the collision event with value function `fun _ ↦ 1`, so
its two-point law `1` on `collisionEvent X i j` and `0` off it is exposed by `indicator_apply`.
-/

@[expose] public section

universe u v

namespace Collisions

variable {Ω : Type u} {I : Type v}

/-- The collision event `{ω | X i ω = X j ω}` of the pair `(i, j)`. -/
def collisionEvent (X : I → Ω → S) (i j : I) : Set Ω :=
  {ω | X i ω = X j ω}

/-- The indicator random variable `C (i, j)` of the event `X i = X j`, taking the value `1` on the
collision event and `0` off it. -/
noncomputable def indicator [DecidableEq S] (X : I → Ω → S) (i j : I) : Ω → ℝ :=
  Set.indicator (collisionEvent X i j) (fun _ ↦ (1 : ℝ))

/-- Values of the collision indicator `C (i, j)`: it equals `1` on the collision event
`X i = X j` and `0` off it. -/
theorem indicator_apply [DecidableEq S] (X : I → Ω → S) (i j : I) (ω : Ω) :
    indicator X i j ω =
      if X i ω = X j ω then (1 : ℝ) else 0 := sorry

/-- The set `K = {(i, j) : 1 ≤ i ≤ n − 1, i + 1 ≤ j ≤ n}` of increasing index pairs, whose
collisions are the unordered pairs of distinct balls. -/
def indexPairs (I : Type v) [Fintype I] [DecidableEq I] [LinearOrder I] : Finset (I × I) :=
  Finset.univ.filter (fun p : I × I ↦ p.1 < p.2)

/-- The collision count `Z = ∑_{(i, j) ∈ K} C (i, j)`, the number of pairs `i < j` with
`X i = X j`. -/
noncomputable def count [DecidableEq S] [Fintype I] [DecidableEq I] [LinearOrder I]
    (X : I → Ω → S) : Ω → ℝ :=
  fun ω ↦ ∑ p ∈ indexPairs I, indicator X p.1 p.2 ω

/-- The source's event `{i, j ∈ K : X i = X j}` of pairs of equal values, indexed by `K`; the
source's claim (a) is that this event family is pairwise independent. -/
def pairEvent (X : I → Ω → S) (p : I × I) : Set Ω := collisionEvent X p.1 p.2

end Collisions
