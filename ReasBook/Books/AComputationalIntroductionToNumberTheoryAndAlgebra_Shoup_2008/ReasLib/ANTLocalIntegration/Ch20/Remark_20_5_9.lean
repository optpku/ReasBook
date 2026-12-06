/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_9_SplitCount

/-!
# Remark 20.5.9

The algorithm finishes after getting `r - 1` non-trivial splits.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] {f : F[X]} {ℓ k : ℕ}

/-- Remark 20.5.9: in Algorithm EDF (§20.4.2) the algorithm finishes after getting `r - 1`
non-trivial splits, where `r := ℓ / k` is the number of distinct monic irreducible factors of
`f`. Since `|H|` starts at `1` (`H = {f}`) and stops at `r`, and every nontrivial split raises the
block count by one, the number of splits is `splitStepCount (I.r) = I.r - 1`. -/
theorem splitStepCount_eq (I : EDFInput F f ℓ k) :
    splitStepCount I.r = I.r - 1 :=
  sorry

/-- Remark 20.5.9, spelling out `r`: Algorithm EDF on an `EDFInput` with `r := ℓ / k` distinct
monic irreducible factors finishes after `ℓ / k - 1` nontrivial splits. -/
theorem splitStepCount_eq_r (I : EDFInput F f ℓ k) :
    splitStepCount I.r = ℓ / k - 1 :=
  sorry

end EdFComplexity

end

@[expose] public section
open Polynomial
namespace ANTLocal.Ch20
theorem edf_actual_successful_split_count {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (f : F[X]) (k : ℕ) (hf : EqualDegreeInput f k)
    (draws : ℕ → F[X] → F[X]) (n : ℕ) :
    let H := edfTrace f k draws
    (∑ t ∈ Finset.range n, (H (t+1)).card - (H t).card) = (H n).card - 1 ∧
    ((H n).card = f.natDegree/k →
      (∑ t ∈ Finset.range n, (H (t+1)).card - (H t).card) = f.natDegree/k - 1) := by sorry
end ANTLocal.Ch20
