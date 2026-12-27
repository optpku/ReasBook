/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic

@[expose] public section

noncomputable section

open scoped LSeries.notation
open Filter Topology

namespace ArithmeticFunction

open EulerProduct

private def weightedArithmeticFunction (a : ArithmeticFunction ℂ) (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => LSeries.term a s n, by simp [LSeries.term]⟩

private theorem weightedArithmeticFunction_isMultiplicative {a : ArithmeticFunction ℂ}
    (s : ℂ) (h : a.IsMultiplicative) : (weightedArithmeticFunction a s).IsMultiplicative := by
  constructor
  · change LSeries.term a s 1 = 1
    simp [LSeries.term, h.map_one]
  · intro m n hmn
    change LSeries.term a s (m*n) = LSeries.term a s m * LSeries.term a s n
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    simp only [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, h.map_mul_of_coprime hmn, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]

theorem tsum_LSeries_term_prime_pow (a : ArithmeticFunction ℂ) (s : ℂ) (p : Nat.Primes) :
    (∑' k : ℕ, LSeries.term (a : ℕ → ℂ) s ((p : ℕ) ^ k)) =
      ∑' k : ℕ, (a : ℕ → ℂ) ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℂ) ^ s := by
  refine tsum_congr fun k ↦ ?_
  rcases eq_or_ne ((p : ℕ) ^ k) 0 with h | h
  · rw [h]; simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero h, Nat.cast_pow]

theorem LSeries_eq_tsum_div (a : ArithmeticFunction ℂ) (s : ℂ) :
    LSeries (a : ℕ → ℂ) s = ∑' n : ℕ, (a : ℕ → ℂ) n / (n : ℂ) ^ s := by
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with h | h
  · rw [h]; simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero h]

theorem summable_norm_LSeries_term_iff (a : ℕ → ℂ) (s : ℂ) :
    Summable (fun n ↦ ‖LSeries.term a s n‖) ↔ Summable (fun n ↦ ‖a n‖ / n ^ s.re) := by
  have h : (fun n ↦ ‖LSeries.term a s n‖) =ᶠ[Filter.cofinite] fun n ↦ ‖a n‖ / n ^ s.re := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨({0} : Set ℕ)ᶜ, ?_, fun n hn ↦ ?_⟩
    · rw [Filter.mem_cofinite]
      simp
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
      simp only [LSeries.norm_term_eq, hn, if_false]
  exact summable_congr_cofinite h

/-- **Euler product of a Dirichlet series (convergence form).** For a multiplicative arithmetic
function `a : ℕ → ℂ` whose Dirichlet series converges absolutely at `s`, the infinite product of
the local prime-power factors converges to the value of the series. -/
theorem IsMultiplicative.eulerProduct_hasProd_LSeries {a : ArithmeticFunction ℂ} (s : ℂ)
    (h_mult : a.IsMultiplicative) (h_abs : Summable (fun n ↦ ‖LSeries.term (a : ℕ → ℂ) s n‖)) :
    HasProd (fun p : Nat.Primes ↦ ∑' k : ℕ, LSeries.term (a : ℕ → ℂ) s ((p : ℕ) ^ k))
      (LSeries (a : ℕ → ℂ) s) :=
  (weightedArithmeticFunction_isMultiplicative s h_mult).eulerProduct_hasProd h_abs

/-- **Euler product of a Dirichlet series (infinite-product identity).** For a multiplicative
arithmetic function `a : ℕ → ℂ` whose Dirichlet series converges absolutely at `s`, the infinite
product of the local prime-power factors equals the value of the series. -/
theorem IsMultiplicative.eulerProduct_tprod_LSeries {a : ArithmeticFunction ℂ} (s : ℂ)
    (h_mult : a.IsMultiplicative) (h_abs : Summable (fun n ↦ ‖LSeries.term (a : ℕ → ℂ) s n‖)) :
    ∏' p : Nat.Primes, (∑' k : ℕ, LSeries.term (a : ℕ → ℂ) s ((p : ℕ) ^ k)) =
      LSeries (a : ℕ → ℂ) s :=
  (h_mult.eulerProduct_hasProd_LSeries s h_abs).tprod_eq

theorem IsMultiplicative.eulerProduct_LSeries {a : ArithmeticFunction ℂ} (s : ℂ)
    (h_mult : a.IsMultiplicative) (h_abs : Summable (fun n ↦ ‖LSeries.term (a : ℕ → ℂ) s n‖)) :
    Tendsto (fun N : ℕ ↦
        ∏ p ∈ Nat.primesBelow N, ∑' k : ℕ, LSeries.term (a : ℕ → ℂ) s ((p : ℕ) ^ k))
      atTop (𝓝 (LSeries (a : ℕ → ℂ) s)) :=
  (weightedArithmeticFunction_isMultiplicative s h_mult).eulerProduct h_abs

end ArithmeticFunction
