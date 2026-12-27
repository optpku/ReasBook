/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic

/-! # Corollary 8.17 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace NumberTheory.LSeries

open EulerProduct

private def weightedArithmeticHom (a : ℕ →*₀ ℂ) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := a n / (n : ℂ) ^ s
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by simp only [map_mul,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,mul_div_mul_comm]

private theorem weighted_tsum_eq_LSeries (a : ℕ →*₀ ℂ) (s : ℂ) :
    (∑' n : ℕ, a n / (n : ℂ) ^ s) = LSeries a s := by
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · exact (LSeries.term_of_ne_zero hn a s).symm

theorem tsum_eq_tprod_of_completelyMultiplicative (a : ℕ →*₀ ℂ) {s : ℂ}
    (h_absSummable : Summable (fun n : ℕ ↦ ‖a n / (n : ℂ) ^ s‖)) :
    (∑' n : ℕ, a n / (n : ℂ) ^ s) =
      ∏' p : Nat.Primes, (1 - a p / ((p : ℕ) : ℂ) ^ s)⁻¹ :=
  (eulerProduct_completely_multiplicative_tprod (f := weightedArithmeticHom a s) h_absSummable).symm

/-- `LSeries`-facing form of the Euler product of a completely multiplicative arithmetic
function: under absolute convergence at `s`, the value `LSeries a s` of the Dirichlet series
equals the product `∏'_p (1 - a(p)/p^s)⁻¹` over the primes. -/
theorem LSeries_eq_tprod_of_completelyMultiplicative (a : ℕ →*₀ ℂ) {s : ℂ}
    (h_absSummable : Summable (fun n : ℕ ↦ ‖a n / (n : ℂ) ^ s‖)) :
    LSeries a s = ∏' p : Nat.Primes, (1 - a p / ((p : ℕ) : ℂ) ^ s)⁻¹ :=
  by rw [← weighted_tsum_eq_LSeries, tsum_eq_tprod_of_completelyMultiplicative a h_absSummable]

/-- Convergence half of the Euler product of a completely multiplicative arithmetic function:
under absolute convergence at `s`, the infinite product `∏'_p (1 - a(p)/p^s)⁻¹` over the primes
converges to `LSeries a s`. -/
theorem LSeriesHasSum_eulerProduct (a : ℕ →*₀ ℂ) {s : ℂ}
    (h_absSummable : Summable (fun n : ℕ ↦ ‖a n / (n : ℂ) ^ s‖)) :
    HasProd (fun p : Nat.Primes ↦ (1 - a p / ((p : ℕ) : ℂ) ^ s)⁻¹) (LSeries a s) :=
  by
    rw [← weighted_tsum_eq_LSeries]
    exact eulerProduct_completely_multiplicative_hasProd (f := weightedArithmeticHom a s) h_absSummable

end NumberTheory.LSeries
