/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_7_1_QthPower
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_8_2

@[expose] public section
namespace DiscreteLog

/-- The printed page 340 omits the logarithm's square. For p = 479 and
q = 2 the least positive nonresidue is 13, already above 2 log 479.
The unit-complement bound is the form of Bach's result stated in §10.5. -/
theorem remark_11_7_1_leastUnitOutsideQthPower_le (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqdiv : q ∣ p - 1) (hGRH : ANTLocal.Ch12.DirichletGRH) :
    (leastUnitOutsideQthPower p q : ℝ) ≤ 3 * (Real.log p)^2 :=
  sorry

theorem printed_linear_log_bound_counterexample :
    leastUnitOutsideQthPower 479 2 = 13 ∧ 2 * Real.log (479 : ℝ) < 13 :=
  sorry

end DiscreteLog
