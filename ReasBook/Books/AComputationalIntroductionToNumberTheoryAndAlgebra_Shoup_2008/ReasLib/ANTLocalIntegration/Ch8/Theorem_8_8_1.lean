/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1

/-!
# Theorem 8.8.1 (statistical distance properties)

The source (numbered Theorem 8.30 there) records, for random variables `X, Y, Z` taking values in a
finite set `S`, that the statistical distance satisfies

* (i) `0 ≤ Δ[X; Y] ≤ 1`,
* (ii) `Δ[X; X] = 0`,
* (iii) `Δ[X; Y] = Δ[Y; X]`,
* (iv) `Δ[X; Z] ≤ Δ[X; Y] + Δ[Y; Z]`.

Since `Δ` depends only on the laws of the variables, the canonical owner is
`PMF.statisticalDistance` on laws `p q : PMF S` (imported from `Ch8.Definition_8_8_1`, whose
atomic companions state exactly these facts). The declarations below are the thin
source-facing bridges in the book's random-variable notation: `X` with law `p` is read
through the pushed-forward law `p.map X`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω S : Type u} {p : PMF Ω} [Fintype S]

/-- Theorem 8.8.1 (1): the lower bound `0 ≤ Δ[X; Y]` for random variables `X, Y : Ω → S`, read via
the pushed-forward laws `p.map X` and `p.map Y`. -/
theorem statisticalDistance_map_nonneg (X Y : Ω → S) :
    0 ≤ (p.map X).statisticalDistance (p.map Y) :=
  sorry

/-- Theorem 8.8.1 (2): the upper bound `Δ[X; Y] ≤ 1` for random variables `X, Y : Ω → S`, read via
the pushed-forward laws `p.map X` and `p.map Y`. -/
theorem statisticalDistance_map_le_one (X Y : Ω → S) :
    (p.map X).statisticalDistance (p.map Y) ≤ 1 :=
  sorry

/-- Theorem 8.8.1 (3): `Δ[X; X] = 0` for a random variable `X : Ω → S`, read via the pushed-forward
law `p.map X`. -/
theorem statisticalDistance_map_self (X : Ω → S) :
    (p.map X).statisticalDistance (p.map X) = 0 :=
  sorry

/-- Theorem 8.8.1 (4): symmetry `Δ[X; Y] = Δ[Y; X]` for random variables `X, Y : Ω → S`, read via
the pushed-forward laws `p.map X` and `p.map Y`. -/
theorem statisticalDistance_map_comm (X Y : Ω → S) :
    (p.map X).statisticalDistance (p.map Y) =
      (p.map Y).statisticalDistance (p.map X) :=
  sorry

/-- Theorem 8.8.1 (5): the triangle inequality
`Δ[X; Z] ≤ Δ[X; Y] + Δ[Y; Z]` for random variables `X, Y, Z : Ω → S`, read via the pushed-forward
laws `p.map X`, `p.map Y`, and `p.map Z`. -/
theorem statisticalDistance_map_triangle (X Y Z : Ω → S) :
    (p.map X).statisticalDistance (p.map Z) ≤
      (p.map X).statisticalDistance (p.map Y) +
        (p.map Y).statisticalDistance (p.map Z) :=
  sorry

end PMF

end ProbabilityTheory

namespace ProbabilityTheory.PMF

/-! Theorem 8.8.1: canonical law-level clauses of the statistical distance, as recorded in the
existing companions `PMF.statisticalDistance_*`. -/

#check @statisticalDistance_nonneg
#check @statisticalDistance_le_one
#check @statisticalDistance_self
#check @statisticalDistance_comm
#check @statisticalDistance_triangle

end ProbabilityTheory.PMF

end
