/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_12_FFT
public import Mathlib.Algebra.Module.LinearMap.Defs

open Polynomial

/-!
# Definition 17.9.1: primitive two-power roots and the evaluation map

This item records the source's primitive `2^n`-th root convention and the evaluation map
`E_{n,ω}`. The reusable transform owner `FFT.dft` already lives in
`Ch17/Exercise_17_9_12_FFT.lean`; the declarations below are the source-facing predicate,
the literal transform definition in the source's coordinate order, and their bridges.
-/

public section

namespace FFT

universe u

variable {R : Type u} [CommRing R]

/-- Definition 17.9.1: for `n ≥ 0` and `ω ∈ R`, `ω` is a primitive `2^n`-th root of unity
when `n = 0` and `ω = 1_R`, or when `n ≥ 1` and `ω ^ (2 ^ (n - 1)) = -1_R`. -/
def IsPrimitiveTwoPowerRoot (ω : R) (n : ℕ) : Prop :=
  (n = 0 ∧ ω = 1) ∨ (n ≠ 0 ∧ ω ^ (2 ^ (n - 1)) = -1)

/-- Unfolding characterization of `IsPrimitiveTwoPowerRoot` by the source's two branches. -/
theorem isPrimitiveTwoPowerRoot_iff (ω : R) (n : ℕ) :
    IsPrimitiveTwoPowerRoot ω n ↔ (n = 0 ∧ ω = 1) ∨ (n ≠ 0 ∧ ω ^ (2 ^ (n - 1)) = -1) :=
  sorry

/-- The `n = 0` branch of Definition 17.9.1: `1_R` is a primitive `1`-st root of unity. -/
theorem isPrimitiveTwoPowerRoot_one (n : ℕ) (hn : n = 0) :
    IsPrimitiveTwoPowerRoot (1 : R) n :=
  sorry

/-- The `n ≥ 1` branch of Definition 17.9.1: `-1_R` is a primitive `2^n`-th root of unity
for every `n ≠ 0`. -/
theorem isPrimitiveTwoPowerRoot_neg_one (n : ℕ) (hn : n = 1) :
    IsPrimitiveTwoPowerRoot (-1 : R) n :=
  sorry

/-- Definition 17.9.1 implies the stated multiplicative-order condition when `2_R ≠ 0_R`
in the `n = 0` branch: the source forces `ω = 1_R`, so the multiplicative order is `1`,
not `2 ^ 0 = 2`. -/
theorem isPrimitiveRoot_zero_of_isPrimitiveTwoPowerRoot
    (h2 : (2 : R) ≠ 0) {ω : R} (h : IsPrimitiveTwoPowerRoot ω 0) :
    IsPrimitiveRoot ω 1 :=
  sorry

/-- Definition 17.9.1 implies the stated multiplicative-order condition when `2_R ≠ 0_R`
in the `n ≥ 1` branch: `ω ^ (2 ^ (n - 1)) = -1_R` makes `ω` a primitive `2^n`-th root
of unity in the sense of `IsPrimitiveRoot`. -/
theorem isPrimitiveRoot_pow_two_of_isPrimitiveTwoPowerRoot
    (h2 : (2 : R) ≠ 0) {ω : R} {n : ℕ} (hn : n ≠ 0) (h : IsPrimitiveTwoPowerRoot ω n) :
    IsPrimitiveRoot ω (2 ^ n) :=
  sorry

/-- Definition 17.9.1: for `n ≥ 0` and `ω` a primitive `2^n`-th root of unity, the
evaluation map `E_{n,ω}` sends `(a₀, …, a_{2^n - 1})` to
`(g(1_R), g(ω), …, g(ω^(2^n - 1)))`, where `g = ∑ j aⱼ Xʲ`. -/
noncomputable def evalMap (n : ℕ) (ω : R) (a : Fin (2 ^ n) → R) : Fin (2 ^ n) → R :=
  fun i ↦ (∑ j : Fin (2 ^ n), C (a j) * X ^ (j : ℕ)).eval (ω ^ (i : ℕ))

/-- Pointwise defining formula for `evalMap`: its `i`-th coordinate is the evaluation of
`∑ j aⱼ Xʲ` at `ω^i`. -/
noncomputable def evalLinearMap (n : ℕ) (ω : R) :
    (Fin (2 ^ n) → R) →ₗ[R] (Fin (2 ^ n) → R) where
  toFun := evalMap n ω
  map_add' := by sorry
  map_smul' := by sorry

theorem evalMap_apply (n : ℕ) (ω : R) (a : Fin (2 ^ n) → R) (i : Fin (2 ^ n)) :
    evalMap n ω a i = (∑ j : Fin (2 ^ n), C (a j) * X ^ (j : ℕ)).eval (ω ^ (i : ℕ)) :=
  sorry

/-- The first coordinate of `evalMap` evaluates `g` at `1_R`, as in the source's vector
`(g(1_R), g(ω), …)`. -/
theorem evalMap_zero (n : ℕ) (ω : R) (a : Fin (2 ^ n) → R) :
    evalMap n ω a 0 = (∑ j : Fin (2 ^ n), C (a j) * X ^ (j : ℕ)).eval 1 :=
  sorry

/-- The source's evaluation map `evalMap` is the canonical transform owner `dft`. -/
theorem evalMap_eq_dft (n : ℕ) (ω : R) (a : Fin (2 ^ n) → R) :
    evalMap n ω a = dft n ω a :=
  sorry

/-- Reverse recognition bridge: the canonical transform owner `dft` is the source's
evaluation map `evalMap`. -/
theorem dft_eq_evalMap (n : ℕ) (ω : R) (a : Fin (2 ^ n) → R) :
    dft n ω a = evalMap n ω a :=
  sorry

end FFT

end
