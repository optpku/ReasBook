/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_8_1_UniformInterval
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1

/-!
# Example 8.8.1: statistical distance of two nested uniform laws

Source (printed as Example 8.40): if `X` has the uniform distribution on `{1, …, m}` and `Y` has
the uniform distribution on `{1, …, m - δ}`, where `δ ∈ {0, …, m - 1}`, then `Δ[X; Y] = δ / m`.

Both laws are placed on the common finite value set `Finset.Icc 1 m`: the right law is uniform on
`{1, …, m - δ}` pushed forward along the value-preserving inclusion `iccToIcc`, so its mass is zero
on the top `δ` values `{m - δ + 1, …, m}`. The distance itself reuses the existing owner
`PMF.statisticalDistance` of Definition 8.8.1.
-/

open MeasureTheory ProbabilityTheory ENNReal

@[expose] public section

namespace ProbabilityTheory

namespace PMF

/-- Example 8.8.1: for `δ < m` (equivalently `δ ∈ {0, …, m - 1}`), the statistical distance
between the uniform law on `{1, …, m}` and the uniform law on `{1, …, m - δ}` is `δ / m`. -/
theorem statisticalDistance_uniformOnIcc (m δ : ℕ) (hδm : δ < m) :
    (uniformOnIcc m (Nat.one_le_of_lt hδm)).statisticalDistance
        (PMF.map (iccToIcc m δ)
          (uniformOnIcc (m - δ) (one_le_sub_of_lt hδm))) =
      (δ : ℝ) / m :=
  sorry

end PMF

end ProbabilityTheory

/-!
Example 8.8.1 reuses the canonical Definition 8.8.1 owner `PMF.statisticalDistance` (two laws on
one finite value type) and its self-distance companion from §8.8, which is the `δ = 0` case.
-/
#check @PMF.statisticalDistance
#check @PMF.statisticalDistance_self
#check @PMF.uniformOnIcc
#check @PMF.uniformOnIcc_apply
#check @PMF.iccToIcc
#check @PMF.uniformOnIcc_apply_eq
#check @PMF.one_le_sub_of_lt
