/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2

/-!
# Remark 5.10.2: origins and generalizations of Conjecture 5.25

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 143.




-/

namespace Nat

open Filter
open scoped Asymptotics Topology

@[expose] public section

/-- Remark 5.10.2: Dickson [33] only conjectured that `P(x)`, the count `Nat.dicksonCounting` of
Conjecture 5.9.2 (Shoup, Conjecture 5.25), tends to infinity. This is the weaker original claim;
the conjectured growth rate is `Nat.dicksonConjecture`, whose `D * x / (Log x)^k` formula is, per
the source, a special case of the Bateman–Horn conjecture [12], generalizing various specific
Hardy–Littlewood conjectures [45]. The hypotheses are those of `Nat.dicksonConjecture`, together
with `0 < k`: the counting version of `P(x)` is the zero function for `k = 0`, so it cannot tend to
infinity and the nonempty family is required for Dickson's weaker claim. -/
theorem dicksonConjecture_tendsto_counting (hDickson : dicksonConjecture) {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ)
    (b : Fin k → ℤ) (hpos : ∀ i, 0 < a i) (hdist : Function.Injective fun i ↦ (a i, b i))
    (hgood : ∀ p, Nat.Prime p → dicksonOmega a b p < p) :
    Tendsto (fun x : ℝ ↦ (dicksonCounting a b x : ℝ)) atTop atTop :=
  sorry

end

end Nat

-- Remark 5.10.2: the growth-rate owners reused behind the theorem above, checked without adding
-- declarations: `Nat.dicksonConjecture` is the conjectured growth formula, and
-- `Nat.dicksonConjecture_iff_tendsto_ratio` its ratio form.
#check @Nat.dicksonCounting
#check @Nat.dicksonConjecture
#check @Nat.dicksonConjecture_iff_tendsto_ratio
#check @Nat.dicksonSingularSeries
