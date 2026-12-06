/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exercise 8.8.2 (Exercise 8.59): statistical distance between the uniform law on `ZMod n` and
the uniform law on the units `(ZMod n)ˣ`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 282.



Since `Δ` depends only on the distributions, both laws are read as probability mass functions on the
common finite value set `ZMod n`: the law of `X` is the uniform law `PMF.uniformOfFintype (ZMod n)`,
and the law of `Y` is the pushforward along the unit coercion
`(PMF.uniformOfFintype (ZMod n)ˣ).map (fun u ↦ (u : ZMod n))` of the uniform law on the unit group
`(ZMod n)ˣ`. The arithmetic hypotheses are made explicit as primes `p q` with `p ≠ q` and equal bit
length `Nat.size p = Nat.size q`, and `n` is the product `p * q`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- Exercise 8.8.2 (Exercise 8.59): for distinct primes `p` and `q` of the same bit length, the
statistical distance between the uniform law on `ZMod (p * q)` and the law of a variable uniform
over the units `(ZMod (p * q))ˣ`, pushed forward to `ZMod (p * q)` along the unit coercion, is at
most `3 * (Real.sqrt (p * q))⁻¹`. -/
theorem statisticalDistance_uniform_zmod_semiprime_le (p q : ℕ) [NeZero (p * q)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hsize : Nat.size p = Nat.size q) :
    (PMF.uniformOfFintype (ZMod (p * q))).statisticalDistance
        ((PMF.uniformOfFintype (ZMod (p * q))ˣ).map (fun u ↦ (u : ZMod (p * q))))
      ≤ 3 * (Real.sqrt (p * q : ℝ))⁻¹ :=
  sorry

/-- Exact-value bridge behind Exercise 8.8.2: for distinct primes `p` and `q`, the statistical
distance between the uniform law on `ZMod (p * q)` and the uniform law on the units
`(ZMod (p * q))ˣ` (pushed forward to `ZMod (p * q)`) is `1 - φ(p * q)/(p * q)`, using
`(p * q).totient` for the unit count `φ(p * q) = (p - 1) * (q - 1)`. -/
theorem statisticalDistance_uniform_units_eq (p q : ℕ) [NeZero (p * q)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (PMF.uniformOfFintype (ZMod (p * q))).statisticalDistance
        ((PMF.uniformOfFintype (ZMod (p * q))ˣ).map (fun u ↦ (u : ZMod (p * q))))
      = 1 - ((p * q).totient : ℝ) / (p * q : ℝ) :=
  sorry

end PMF

end ProbabilityTheory
