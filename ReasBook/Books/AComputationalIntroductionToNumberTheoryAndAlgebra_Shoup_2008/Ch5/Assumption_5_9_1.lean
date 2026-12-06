/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Assumption 5.9.1: numerical support and the insufficiency of the Riemann hypothesis

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 142.



The source asserts no formal proposition here. Conjecture 5.25 is the repository's
`Nat.dicksonConjecture` (Conjecture 5.9.2, Dickson's conjecture), with concrete count
`Nat.dicksonCounting` and singular series `Nat.dicksonSingularSeries`; the Riemann hypothesis is
mathlib's `RiemannHypothesis`. The remark is meta-mathematical: it reports numerical support and a
lack of expected proof, and it mentions the Riemann hypothesis (and its generalizations) only as an
insufficient strategy. Neither "well supported by numerical evidence" nor "little hope of proof
soon" is formalized, and no implication between `RiemannHypothesis` and `Nat.dicksonConjecture` is
asserted in either direction, since the source speaks of plausibility rather than formal
unprovability.
-/

-- Assumption 5.9.1: check-only record of the canonical owners appearing in this remark; no
-- formal claim about numerical support or provability is asserted.
#check Nat.dicksonConjecture
#check Nat.dicksonCounting
#check Nat.dicksonSingularSeries
#check RiemannHypothesis
