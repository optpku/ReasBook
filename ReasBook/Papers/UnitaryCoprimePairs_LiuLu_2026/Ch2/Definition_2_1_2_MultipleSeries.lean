/-
Authors: Yankun Wang
-/

module

public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1_Multiplicative
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

public section

/-!
# Multiple Dirichlet series

This module owns the summand and the total sum of an `r`-variable multiple
Dirichlet series, together with the weight `∑ i, ν i * Re (s i)` governing the
prime-local factors.  The summand vanishes when a coordinate is zero, so the
ambient index remains `Fin r → ℕ` while the sum ranges over positive tuples only.
-/

namespace MultiplicativeTuple

/-- The weight `ν₁ * Re s₁ + ⋯ + νᵣ * Re sᵣ` of a prime-power exponent tuple,
used both in the real local factors and in the complex denominators. -/
@[expose] public noncomputable def coordExp {r : ℕ} (s : Fin r → ℂ) (ν : Fin r → ℕ) : ℝ :=
  ∑ i, (ν i : ℝ) * (s i).re

/-- Value of `coordExp`. -/
public theorem coordExp_apply {r : ℕ} (s : Fin r → ℂ) (ν : Fin r → ℕ) :
    coordExp s ν = ∑ i, (ν i : ℝ) * (s i).re := rfl

/-- The weight of the empty exponent tuple is zero. -/
public theorem coordExp_zero {r : ℕ} (s : Fin r → ℂ) : coordExp s (0 : Fin r → ℕ) = 0 := by simp [coordExp]

/-- The summand `f (n₁, …, nᵣ) / (n₁ ^ s₁ * ⋯ * nᵣ ^ sᵣ)` of the multiple
Dirichlet series, taken to be `0` when some coordinate is `0`. -/
@[expose] public noncomputable def multipleSeriesTerm {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (n : Fin r → ℕ) : ℂ :=
  if ∀ i, 1 ≤ n i then f n / ∏ i, (n i : ℂ) ^ (s i) else 0

/-- Value of `multipleSeriesTerm`. -/
public theorem multipleSeriesTerm_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ)
    (n : Fin r → ℕ) :
    multipleSeriesTerm f s n = if ∀ i, 1 ≤ n i then f n / ∏ i, (n i : ℂ) ^ (s i) else 0 := rfl

/-- On positive tuples the summand is the displayed fraction. -/
public theorem multipleSeriesTerm_of_pos {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ)
    {n : Fin r → ℕ} (hn : ∀ i, 1 ≤ n i) :
    multipleSeriesTerm f s n = f n / ∏ i, (n i : ℂ) ^ (s i) := by simp [multipleSeriesTerm, hn]

/-- The summand vanishes on tuples with a zero coordinate. -/
public theorem multipleSeriesTerm_of_not_pos {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ)
    {n : Fin r → ℕ} (hn : ¬ ∀ i, 1 ≤ n i) : multipleSeriesTerm f s n = 0 := by simp [multipleSeriesTerm, hn]

/-- The multiple Dirichlet series `D (f; s₁, …, sᵣ)`, i.e. the sum of
`multipleSeriesTerm f s` over all tuples `n : Fin r → ℕ`. -/
@[expose] public noncomputable def MultipleSeries {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) : ℂ :=
  ∑' n, multipleSeriesTerm f s n

/-- The multiple Dirichlet series is the total sum of its summand. -/
public theorem multipleSeries_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ) :
    MultipleSeries f s = ∑' n, multipleSeriesTerm f s n := rfl

end MultiplicativeTuple
