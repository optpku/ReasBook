/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-!
# Tuple laws of uniform random functions and uniform random permutations

For a finite nonempty type `S` and a fixed tuple `s : Fin n → S`, these are the laws of the
ordered tuples `(F (s i))` and `(G (s i))`, where `F` and `G` are uniform on all functions
`S → S` and on all permutations `Equiv.Perm S` respectively. They are the concrete non-Prop data
behind Exercise 8.8.11 and are exposed directly, so later files can consume the sampling laws
without importing the full source-facing statement.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u

namespace ProbabilityTheory

namespace PMF

/-- `PMF.uniformFunTupleLaw S n s` is the law of the ordered tuple `(F (s i))`, where `F` is
uniform on all functions `S → S`; it is the pushforward of `PMF.uniformOfFintype (S → S)` along
`fun f i ↦ f (s i) : Fin n → S`. -/
noncomputable def uniformFunTupleLaw (S : Type u) [Fintype S] [Nonempty S]
    (n : ℕ) (s : Fin n → S) : PMF (Fin n → S) :=
  letI := Fintype.ofFinite (S → S)
  letI := Fintype.ofFinite (Equiv.Perm S)
  (PMF.uniformOfFintype (S → S)).map fun f i ↦ f (s i)

/-- `PMF.uniformPermTupleLaw S n s` is the law of the ordered tuple `(G (s i))`, where `G` is
uniform on all permutations of `S`; it is the pushforward of `PMF.uniformOfFintype (Equiv.Perm S)`
along `fun π i ↦ π (s i) : Fin n → S`. -/
noncomputable def uniformPermTupleLaw (S : Type u) [Fintype S] [Nonempty S]
    (n : ℕ) (s : Fin n → S) : PMF (Fin n → S) :=
  letI := Fintype.ofFinite (S → S)
  letI := Fintype.ofFinite (Equiv.Perm S)
  (PMF.uniformOfFintype (Equiv.Perm S)).map fun π i ↦ π (s i)

/-- Elementwise law of `PMF.uniformFunTupleLaw`: for injective `s : Fin n → S`, every tuple
`t : Fin n → S` has mass `(Fintype.card S)⁻¹ ^ n`, because the `n` coordinates of `t` prescribe the
values of `F` at the `n` distinct points `s i` while the remaining values are free. -/
theorem uniformFunTupleLaw_apply (S : Type u) [Fintype S] [Nonempty S] (n : ℕ)
    (s : Fin n → S) (hs : Function.Injective s) (t : Fin n → S) :
    uniformFunTupleLaw S n s t = ((Fintype.card S : ℝ≥0∞)⁻¹) ^ n :=
  sorry

/-- Elementwise law of `PMF.uniformPermTupleLaw`: the mass of a tuple `t : Fin n → S` under the
uniform permutation law is `n! / (Fintype.card S)!` if `t` is injective (sampling without
replacement) and `0` otherwise. The law does not depend on the fixed tuple `s`. -/
theorem uniformPermLaw_apply (S : Type u) [Fintype S] [Nonempty S] (n : ℕ)
    (s : Fin n → S) (t : Fin n → S) [Decidable (Function.Injective t)] :
    uniformPermTupleLaw S n s t =
      if Function.Injective t then (n.factorial : ℝ≥0∞) / (Fintype.card S).factorial else 0 :=
  sorry

/-- Elementwise law of `PMF.uniformPermTupleLaw` at the sampled tuple `s : Fin n → S`: if `s` is
injective, its mass is `n! / (Fintype.card S)!`, and it is `0` otherwise. -/
theorem uniformPermTupleLaw_apply (S : Type u) [Fintype S] [Nonempty S] (n : ℕ)
    (s : Fin n → S) [Decidable (Function.Injective s)] :
    uniformPermTupleLaw S n s s =
      if Function.Injective s then (n.factorial : ℝ≥0∞) / (Fintype.card S).factorial else 0 :=
  sorry

end PMF

end ProbabilityTheory
