/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_8_4_Mixture
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Data.Fintype.Pi

/-!
# The statistical distance as a maximum over predicates

The reusable law-level owners behind Remark 8.8.2 (the max formula for Theorem 8.31). For a
probability mass function `p` on a finite value set `S` and a predicate `φ : S → Bool`, the *test
imbalance* `PMF.testImbalance p φ q = |P[φ(X)] − P[φ(Y)]|` measures how differently `φ` is
distributed under the laws `p` and `q`, read through the predicate mass `PMF.phiMass`.

The statistical distance is then the maximum of this imbalance over all predicates,
`PMF.statisticalDistanceOf p q = max { |P[φ(X)] − P[φ(Y)]| : φ : S → Bool }`, computed as the
finite maximum `Finset.univ.sup'` over the finite index type `S → Bool`. Its defining formula is
true by `rfl`. Only the companion laws (the pointwise bound, attainedness, and the identification
with `PMF.statisticalDistance`) are proof obligations.
-/

open ProbabilityTheory Finset

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- `PMF.testImbalance p φ q` is the real-valued imbalance `|P[φ(X)] - P[φ(Y)]|` of a predicate
`φ : S → Bool` between the probability mass functions `p` and `q` on a finite value set `S`, the
single test appearing in the max formula of Remark 8.8.2 (Theorem 8.31). -/
noncomputable def testImbalance [Fintype S] (p : PMF S) (φ : S → Bool) (q : PMF S) : ℝ :=
  |p.phiMass φ - q.phiMass φ|

/-- Defining formula for `PMF.testImbalance`: it is the absolute difference
`|∑_{s : φ s = true} p s - ∑_{s : φ s = true} q s|` of the predicate masses. -/
theorem testImbalance_def [Fintype S] (p : PMF S) (φ : S → Bool) (q : PMF S) :
    p.testImbalance φ q =
      |(∑ s with φ s = true, (p s).toReal) - ∑ s with φ s = true, (q s).toReal| :=
  sorry

end PMF

end ProbabilityTheory

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

end PMF

end ProbabilityTheory

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- `PMF.statisticalDistanceOf p q` is the statistical distance of two probability mass functions
`p q` on a finite value set `S` read as the maximum, over all predicates `φ : S → Bool`, of the
test imbalance `|P[φ(X)] - P[φ(Y)]|`. The finite maximum is taken with `Finset.univ.sup'` over the
finite predicate type `S → Bool`, anchored at the concrete test `fun _ => false`. -/
noncomputable def statisticalDistanceOf [Fintype S] [DecidableEq S] (p q : PMF S) : ℝ :=
  univ.sup' (⟨fun _ => false, mem_univ _⟩ : (univ : Finset (S → Bool)).Nonempty)
    (fun φ : S → Bool => p.testImbalance φ q)

/-- Defining formula for `PMF.statisticalDistanceOf`: it is the finite supremum of
`|P[φ(X)] - P[φ(Y)]|` over all predicates `φ : S → Bool`, which holds definitionally. -/
theorem statisticalDistanceOf_def [Fintype S] [DecidableEq S] (p q : PMF S) :
    p.statisticalDistanceOf q =
      univ.sup' (⟨fun _ => false, mem_univ _⟩ : (univ : Finset (S → Bool)).Nonempty)
        (fun φ : S → Bool => p.testImbalance φ q) :=
  by unfold statisticalDistanceOf; rfl

end PMF

end ProbabilityTheory

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- Pointwise bound for `PMF.statisticalDistanceOf`: every predicate `φ` has test imbalance
`|P[φ(X)] - P[φ(Y)]|` at most the maximum `Δ[p; q]`. -/
theorem testImbalance_le_statisticalDistanceOf [Fintype S] [DecidableEq S] (p q : PMF S)
    (φ : S → Bool) :
    p.testImbalance φ q ≤ p.statisticalDistanceOf q :=
  sorry

/-- The maximum in `PMF.statisticalDistanceOf` is attained: some predicate `φ : S → Bool` realizes
the test imbalance `|P[φ(X)] - P[φ(Y)]| = Δ[p; q]`. -/
theorem exists_testImbalance_eq_statisticalDistanceOf [Fintype S] [DecidableEq S] (p q : PMF S) :
    ∃ φ : S → Bool, p.testImbalance φ q = p.statisticalDistanceOf q :=
  sorry

/-- The extremal set of Theorem 8.31: assuming `S` is nonempty and has decidable equality, the
predicate `φ₀ s := ((p s).toReal < (q s).toReal)` attains the maximum, so
`Δ[p; q] = |P[φ₀(X)] - P[φ₀(Y)]|`. -/
theorem testImbalance_lt_eq_statisticalDistanceOf [Fintype S] [DecidableEq S] [Nonempty S]
    (p q : PMF S) :
    p.testImbalance (fun s => (p s).toReal < (q s).toReal) q = p.statisticalDistanceOf q :=
  sorry

/-- Bridge to Definition 8.8.1: the maximum of the test imbalance over all predicates is at most
the `L¹` statistical distance `2⁻¹ * ∑ s, |p s - q s|`, the bound direction of Theorem 8.31. -/
theorem statisticalDistanceOf_le_statisticalDistance [Fintype S] [DecidableEq S] (p q : PMF S) :
    p.statisticalDistanceOf q ≤ p.statisticalDistance q :=
  sorry

end PMF

end ProbabilityTheory
