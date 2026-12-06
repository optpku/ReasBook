/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_8_11_TupleLaw

/-!
# Exercise 8.8.11: statistical distance between random functions and random permutations

The source exercise (EXERCISE 8.68) states: let `S` be a set of size `m ≥ 1`; let `F` be uniformly
distributed over all functions `S → S` and `G` uniformly distributed over all permutations of `S`;
for distinct fixed elements `s₁, …, sₙ ∈ S`,
`Δ[F s₁, …, F sₙ; G s₁, …, G sₙ] ≤ n (n - 1) / (2 m)`.

The two laws are the concrete data `PMF.uniformFunTupleLaw` and `PMF.uniformPermTupleLaw` of
`Ch8.Exercise_8_8_11_TupleLaw` (pushforwards of `PMF.uniformOfFintype`), and `Δ` is the owner
`PMF.statisticalDistance` of `Ch8.Definition_8_8_1_StatisticalDistance`. The source set of size
`m ≥ 1` is a finite nonempty type `S`, with `m = Fintype.card S`, and distinctness of the fixed
elements is the injectivity of `s : Fin n → S`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

/-- Exercise 8.8.11 (EXERCISE 8.68): for a finite set `S` of size `m ≥ 1`, if `F` is uniform on
all functions `S → S`, `G` is uniform on all permutations `Equiv.Perm S`, and `s : Fin n → S` is
injective (the distinct fixed elements `s₁, …, sₙ`), then the statistical distance
`Δ[F (s i); G (s i)]` between the laws of the tuples `(F (s i))` and `(G (s i))` is at most
`n (n - 1) / (2 m)`, where `m = Fintype.card S`. -/
theorem statisticalDistance_uniform_fun_perm_le (S : Type u) [Fintype S] [Nonempty S] (n : ℕ)
    (s : Fin n → S) (hs : Function.Injective s) :
    (uniformFunTupleLaw S n s).statisticalDistance (uniformPermTupleLaw S n s) ≤
      (n : ℝ) * ((n : ℝ) - 1) / (2 * (Fintype.card S : ℝ)) :=
  sorry

end PMF

end ProbabilityTheory
