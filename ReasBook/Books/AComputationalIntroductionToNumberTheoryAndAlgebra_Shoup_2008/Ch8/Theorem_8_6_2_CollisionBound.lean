/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_1
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finset.Sym
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENNReal.Inv

/-!
# Boole's inequality for the balls-and-bins collision event

The reusable collision estimates behind the source's Theorem 8.26 (`Theorem 8.6.2`). For the
experiment `B : Setup Ω` of §8.6, the collision event `𝒞 = B.collision` is the union of the
events
`{X i = X j}` over unordered pairs `{i, j}` of distinct balls `i ≠ j`. The source's set
`I^(2) := {J ⊆ I : |J| = 2}` is represented by the unordered pairs `{i, j}` of distinct balls,
i.e. the non-diagonal nodes of `Sym2 B.I`, and `nodeCount I` counts them:
`|I^(2)| = n (n - 1)/2`. Summing the pair probabilities with Theorem 8.6.1 gives
`P [𝒞] ≤ |I^(2)|/m`, hence the source bound `P [𝒞] ≤ n (n - 1)/(2m)`, which is owned by the
labelled target `Ch8.Theorem_8_6_2`.
-/

open MeasureTheory ProbabilityTheory

public section

universe u v

namespace BallsAndBins

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The number `|I^(2)|` of unordered pairs `{i, j}` of distinct balls, i.e. of two-element subsets
`J ⊆ I`. It is the number of non-diagonal nodes of `Sym2 I`, the images of the off-diagonal ordered
pairs `(i, j)`, `i ≠ j`, under `Sym2.mk`; by `Sym2.card_image_offDiag` this is `n.choose 2`, where
`n = |I|`. -/
noncomputable def nodeCount (I : Type v) [DecidableEq I] [Fintype I] : ℕ :=
  (Finset.univ.offDiag.image (Sym2.mk.uncurry : I × I → Sym2 I)).card

/-- `nodeCount` computes as `n.choose 2`, the source's count `|I^(2)| = n (n - 1)/2`. -/
theorem nodeCount_spec (I : Type v) [DecidableEq I] [Fintype I] :
    nodeCount I = (Fintype.card I).choose 2 := sorry

/-- The `Sym2 I` nodes not on the diagonal `Sym2.IsDiag` are exactly the unordered pairs `{i, j}`
of distinct balls `I^(2)`, and they are counted by `nodeCount I`. -/
theorem nodeCount_eq_choose_two (I : Type v) [DecidableEq I] [Fintype I] :
    nodeCount I = Fintype.card {p : Sym2 I // ¬ p.IsDiag} := sorry

/-- The collision event of one unordered pair `p = s(i, j)` of balls, `{ω | B.X i ω = B.X j ω}`.
The predicate uses one of the two balls of `p` as the first argument and the other one as the second
argument, so the event is well defined independently of the chosen representative. -/
def collisionPair (B : Setup Ω) (p : Sym2 B.I) : Set Ω :=
  {ω | ∃ i j : B.I, p = s(i, j) ∧ B.X i ω = B.X j ω}

/-- The pair event of two distinct balls `i ≠ j` is the event `{ω | X i ω = X j ω}` used in the
source's sum, and its probability is `P [X i = X j]`. -/
theorem collisionPair_mk (B : Setup Ω) (i j : B.I) (hij : i ≠ j) :
    collisionPair B s(i, j) = {ω | B.X i ω = B.X j ω} := sorry

/-- The collision event of an unordered pair depends only on the pair as a set: swapping the two
balls gives the same event. -/
theorem collisionPair_mk_comm (B : Setup Ω) (i j : B.I) :
    collisionPair B s(i, j) = collisionPair B s(j, i) := sorry

/-- The probability of the pair event `collisionPair B p`. -/
noncomputable def collisionPairProbability (B : Setup Ω) (p : Sym2 B.I) : ENNReal :=
  B.P (collisionPair B p)

/-- The sum of the pair probabilities `P [X_i = X_j]` over the unordered pairs `I^(2)` of distinct
balls, the right-hand side of Boole's inequality in the source's proof. Diagonal nodes are skipped,
so each unordered pair is counted exactly once. -/
noncomputable def collisionPairSum (B : Setup Ω) : ENNReal :=
  ∑ p : Sym2 B.I, if p.IsDiag then 0 else collisionPairProbability B p

/-- The collision event is the union of the pair events over the distinct unordered pairs:
`𝒞 = ⋃ {p.event : p ∈ I^(2)}`. -/
theorem collision_eq_iUnion_pair (B : Setup Ω) :
    B.collision = {ω | ∃ p : Sym2 B.I, ¬ p.IsDiag ∧ ω ∈ collisionPair B p} := sorry

/-- Each pair event is measurable when every coordinate is measurable and `S` has measurable
singletons. -/
theorem measurableSet_collisionPair (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    [MeasurableSingletonClass B.S] (p : Sym2 B.I) : MeasurableSet (collisionPair B p) := sorry

/-- Boole's inequality (8.6) applied to the pair events: the probability of a collision is at most
the sum of the probabilities of the pair events over `I^(2)`. -/
theorem collisionProbability_le_pairSum (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    [MeasurableSingletonClass B.S] : B.P B.collision ≤ collisionPairSum B := sorry

/-- The pair events of distinct balls have probability `1/m` by Theorem 8.6.1. -/
theorem collisionPairProbability_eq_inv_card (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hPair : B.IsPairwiseIndependent) [MeasurableSingletonClass B.S]
    (i j : B.I) (hij : i ≠ j) :
    collisionPairProbability B s(i, j) = (Fintype.card B.S : ENNReal)⁻¹ := sorry

/-- The pair sum evaluates to `|I^(2)|/m`. -/
theorem collisionPairSum_eq_nodeCount_div (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hPair : B.IsPairwiseIndependent) [MeasurableSingletonClass B.S] :
    collisionPairSum B = (nodeCount B.I : ENNReal) * (Fintype.card B.S : ENNReal)⁻¹ := sorry

/-- Canonical collision estimate: under pairwise independence and uniformity,
`P [𝒞] ≤ |I^(2)|/m = nodeCount I / m`. -/
theorem collisionProbability_le_nodeCount (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hPair : B.IsPairwiseIndependent) [MeasurableSingletonClass B.S] :
    B.P B.collision ≤ (nodeCount B.I : ENNReal) * (Fintype.card B.S : ENNReal)⁻¹ := sorry

/-- Two independent ways of writing the pair count: `nodeCount I = n(n - 1)/2` is equivalent to
`2 · nodeCount I = n (n - 1)`, where `n = |I|`. -/
theorem nodeCount_mul_two (I : Type v) [DecidableEq I] [Fintype I] :
    2 * nodeCount I = Fintype.card I * (Fintype.card I - 1) := sorry

/-- The division bridge `|I^(2)|/m ≤ n (n - 1)/(2m)` for `m > 0`, the only place where the factor
`2` enters the `ENNReal` estimate. -/
theorem nodeCount_div_card_le (I : Type v) [DecidableEq I] [Fintype I] (m : ℕ) (hm : 0 < m) :
    (nodeCount I : ENNReal) * (m : ENNReal)⁻¹ ≤
      ((Fintype.card I * (Fintype.card I - 1) : ℕ) : ENNReal) * (2 * m : ENNReal)⁻¹ := sorry

end BallsAndBins
