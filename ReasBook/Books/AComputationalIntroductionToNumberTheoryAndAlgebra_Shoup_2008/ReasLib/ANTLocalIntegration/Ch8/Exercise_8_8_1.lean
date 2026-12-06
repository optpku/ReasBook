/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Exercise 8.8.1 (source label "EXERCISE 8.58"): statistical distance `Δ[X, Y; X, XY]`

Let `X` and `Y` be independent random variables, each uniformly distributed over `ZMod p` with `p`
prime, so that `(X, Y)` is uniform on `ZMod p × ZMod p`. The quantity `Δ[X, Y; X, XY]` compares the
joint law of `(X, Y)` with the joint law of `(X, X * Y)`. The latter is the pushforward of the
uniform law on `ZMod p × ZMod p` along `twinMul (x, y) = (x, x * y)`. For a target `(a, b)` the
fiber of `twinMul` has one point when `a ≠ 0`, namely `(a, b / a)`, and is empty when `a = 0`,
so the pushforward is uniform on the `p * (p - 1)` pairs with nonzero first coordinate. Hence
`Δ[X, Y; X, XY] = 1 - (p * (p - 1)) / (p * p) = p⁻¹`.

The main source-facing entry is `PMF.statisticalDistance_map_uniform_zmod_pair`, which states
`Δ[X, Y; X, XY]` for random variables `X`, `Y` with a PMF `P` on their sample space, given the
joint-law hypotheses that `(X, Y)` is uniform on `ZMod p × ZMod p` and that `(X, X * Y)` is its
pushforward along `twinMul`. The law-level computation `PMF.statisticalDistance_uniform_zmod_pair`,
the counting helper `PMF.card_fiber_twinMul`, the joint-law transfer
`PMF.map_pair_mul_eq_map_twinMul`, and the independence-to-product-law passage
`PMF.hasLaw_pair_uniform` are supporting core API.
-/

open MeasureTheory ProbabilityTheory

public section

universe u

namespace ProbabilityTheory

namespace PMF

/-- The pair map `(x, y) ↦ (x, x * y)` sending the pair `(X, Y)` of random variables to the pair
`(X, X * Y)` whose statistical distance from `(X, Y)` is computed in Exercise 8.8.1. -/
def twinMul : ∀ (p : ℕ), ZMod p × ZMod p → ZMod p × ZMod p :=
  fun _ xy ↦ (xy.1, xy.1 * xy.2)

/-- Defining equation for `PMF.twinMul`: it sends `(x, y)` to `(x, x * y)`. -/
theorem twinMul_apply (p : ℕ) (x y : ZMod p) : twinMul p (x, y) = (x, x * y) :=
  sorry

/-- Counting the fibers of `PMF.twinMul` over `ZMod p` for a prime `p`: the fiber over `(a, b)` has
`1` element when `a ≠ 0` and `0` elements when `a = 0`. -/
theorem card_fiber_twinMul (p : ℕ) (hp : p.Prime) (a b : ZMod p) :
    Nat.card {xy : ZMod p × ZMod p // twinMul p xy = (a, b)} = if a = 0 then (if b = 0 then p else 0) else 1 :=
  sorry

/-- The law-level computation behind Exercise 8.8.1: for a prime `p`, the statistical distance
between the uniform law on `ZMod p × ZMod p` (the joint law of independent uniform variables `X`,
`Y` on `ZMod p`) and its pushforward along `twinMul` (the joint law of `X` and `X * Y`) equals
`(p : ℝ)⁻¹ = 1 / p`. -/
theorem statisticalDistance_uniform_zmod_pair (p : ℕ) [Fintype (ZMod p)] (hp : p.Prime) :
    (PMF.uniformOfFintype (ZMod p × ZMod p)).statisticalDistance
        ((PMF.uniformOfFintype (ZMod p × ZMod p)).map (twinMul p)) =
      ((p : ℝ) - 1) / (p : ℝ) ^ 2 :=
  sorry

/-- The independence-to-product-law passage behind Exercise 8.8.1: if `X` and `Y` are independent
under the probability measure `μ`, with `X` and `Y` each uniform on `ZMod p` for a prime `p`, then
the pair `(X, Y)` has as law the uniform probability measure on `ZMod p × ZMod p`. -/
theorem hasLaw_pair_uniform {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} [Fintype (ZMod p)] (hp : p.Prime) {X Y : Ω → ZMod p}
    (hXY : IndepFun X Y μ)
    (hX : HasLaw X (PMF.uniformOfFintype (ZMod p)).toMeasure μ)
    (hY : HasLaw Y (PMF.uniformOfFintype (ZMod p)).toMeasure μ) :
    HasLaw (fun ω ↦ (X ω, Y ω)) (PMF.uniformOfFintype (ZMod p × ZMod p)).toMeasure μ :=
  sorry

/-- Product-law passage for the multiplicative pair `(X, X * Y)`: the joint law of `(X, X * Y)` is
the pushforward along `PMF.twinMul` of the joint law of `(X, Y)`, i.e.
`P.map (fun ω ↦ (X ω, X ω * Y ω)) = (P.map (fun ω ↦ (X ω, Y ω))).map (twinMul p)`. -/
theorem map_pair_mul_eq_map_twinMul {Ω : Type u} (P : PMF Ω) (p : ℕ) (X Y : Ω → ZMod p) :
    P.map (fun ω ↦ (X ω, X ω * Y ω)) =
      (P.map (fun ω ↦ (X ω, Y ω))).map (twinMul p) :=
  sorry

/-- Exercise 8.8.1 (source label "EXERCISE 8.58"): if `X` and `Y` are independent random variables,
each uniformly distributed over `ZMod p` for a prime `p`, then
`Δ[X, Y; X, XY] = (p : ℝ)⁻¹ = 1 / p`. The joint law of `(X, Y)` is the uniform law on
`ZMod p × ZMod p` and the joint law of `(X, X * Y)` is its pushforward along `twinMul`. -/
theorem statisticalDistance_map_uniform_zmod_pair {Ω : Type u} (P : PMF Ω) {p : ℕ}
    [Fact p.Prime] (X Y : Ω → ZMod p)
    (hXYlaw : P.map (fun ω ↦ (X ω, Y ω)) = PMF.uniformOfFintype (ZMod p × ZMod p)) :
    (P.map (fun ω ↦ (X ω, Y ω))).statisticalDistance
        (P.map (fun ω ↦ (X ω, X ω * Y ω))) =
      ((p : ℝ) - 1) / (p : ℝ) ^ 2 :=
  sorry

end PMF

end ProbabilityTheory

end
