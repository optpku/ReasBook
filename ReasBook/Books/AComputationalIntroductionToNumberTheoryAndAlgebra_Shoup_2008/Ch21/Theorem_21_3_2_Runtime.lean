/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

/-!
# The `O(len(n)^16.5)` running-time predicate of Theorem 21.3.2

Shoup, Theorem 21.3 (numbered Theorem 21.3.2 here): "Algorithm AKS can be implemented so that its
running time is `O(len(n)^16.5)`", where `len(n) = Nat.size n` is the repository bit-length
convention.

This module owns the reusable Prop-valued carrier `AKS.IsAks16Time` for that claim: an explicit
integer operation count `cost : ℕ → ℕ` (an observable datum, never a proof term) is said to be an
`O(len(n)^16.5)` implementation when its real-valued reading is `O` of `len(n)^(33/2)` at the
filter `atTop`. The fractional exponent `16.5 = 33/2` is spelled with `Real.rpow`; the threshold
form with `len(n)^16 * sqrt(len n)` is a bridge view. The filter `atTop` absorbs the finite initial
segment below the source's input regime `n > 1`, which is recorded separately by the cost model in
`Ch21.Theorem_21_3_2_Cost`.
-/

public section

open Filter Asymptotics
open scoped Asymptotics

namespace AKS

/-- `AKS.IsAks16Time cost`: the operation count `cost` runs in time `O(len(n)^16.5)`, i.e.
`(fun n ↦ (cost n : ℝ)) =O[atTop] fun n ↦ (len n : ℝ) ^ (33/2)`, with `len(n) = Nat.size n` and
the fractional exponent read as the real number `33/2 = 16.5`. -/
def IsAks16Time (cost : ℕ → ℕ) : Prop :=
  (fun n : ℕ ↦ (cost n : ℝ)) =O[atTop] fun n : ℕ ↦ (Nat.size n : ℝ) ^ (33 / 2 : ℝ)

/-- Specification of `AKS.IsAks16Time`: `cost` runs in time `O(len(n)^16.5)` exactly when some
constant `C` bounds `cost n` by `C · len(n)^(33/2)` for all sufficiently large inputs `n`. -/
theorem isAks16Time_iff (cost : ℕ → ℕ) :
    IsAks16Time cost ↔
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        (cost n : ℝ) ≤ C * (Nat.size n : ℝ) ^ (33 / 2 : ℝ) :=
  by
    unfold IsAks16Time
    rw [Asymptotics.isBigO_iff]
    simp only [Real.norm_eq_abs, Nat.abs_cast,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- `AKS.IsAksTimeAt cost C N`: the explicit threshold form of the running-time bound, namely
`cost n ≤ C · len(n)^(33/2)` for every input `n ≥ N`, with `len(n) = Nat.size n`. -/
def IsAksTimeAt (cost : ℕ → ℕ) (C : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → (cost n : ℝ) ≤ C * (Nat.size n : ℝ) ^ (33 / 2 : ℝ)

/-- Threshold-to-asymptotic bridge for the running-time bound: an explicit constant/threshold
bound `AKS.IsAksTimeAt cost C N` implies `AKS.IsAks16Time cost`. -/
theorem isAks16Time_of_isAksTimeAt {cost : ℕ → ℕ} {C : ℝ} {N : ℕ}
    (h : IsAksTimeAt cost C N) : IsAks16Time cost :=
  by
    exact (isAks16Time_iff _).2 ⟨C, eventually_atTop.2 ⟨N, h⟩⟩

/-- Converse threshold view: an `O(len(n)^16.5)` operation count admits an explicit constant and
threshold bound `AKS.IsAksTimeAt`. -/
theorem isAksTimeAt_of_isAks16Time {cost : ℕ → ℕ} (h : IsAks16Time cost) :
    ∃ C : ℝ, ∃ N : ℕ, IsAksTimeAt cost C N :=
  by
    obtain ⟨C, hC⟩ := (isAks16Time_iff _).1 h
    exact ⟨C, eventually_atTop.1 hC⟩

/-- Transport of the running-time bound under a pointwise smaller operation count: if `cost₁`
runs in time `O(len(n)^16.5)` and `cost₂ n ≤ cost₁ n` for all inputs, then so does `cost₂`. -/
theorem isAks16Time_mono {cost₁ cost₂ : ℕ → ℕ} (h : IsAks16Time cost₁)
    (hle : ∀ n : ℕ, cost₂ n ≤ cost₁ n) : IsAks16Time cost₂ :=
  by
    obtain ⟨C, hC⟩ := (isAks16Time_iff _).1 h
    refine (isAks16Time_iff _).2 ⟨C, hC.mono fun n hn ↦ ?_⟩
    exact (show (cost₂ n : ℝ) ≤ cost₁ n by exact_mod_cast hle n).trans hn

/-- Normalization of the source's factorization `len(n)^16 · sqrt(len n)` to the real power
`len(n)^(33/2)`: the operation count `fun n ↦ cost n * ⌊sqrt(len n)⌋` runs in time
`O(len(n)^16.5)` whenever `cost` is bounded by a constant multiple of `len(n)^16`. This converts
the step-5 loop count `aksLoopBound` (which contributes `⌊sqrt r⌋ ≤ r`) into the real-power
exponent used by `AKS.IsAks16Time`. -/
theorem isAks16Time_mul_sqrt_size {cost : ℕ → ℕ} {C : ℝ}
    (h : ∀ n : ℕ, 1 < n → (cost n : ℝ) ≤ C * (Nat.size n : ℝ) ^ 16) :
    IsAks16Time fun n ↦ cost n * Nat.sqrt (Nat.size n) :=
  by
    apply (isAks16Time_iff _).2
    refine ⟨C, eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩⟩
    rw [Nat.cast_mul]
    have hnonneg : 0 ≤ (Nat.size n : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ (cost n : ℝ) * Real.sqrt (Nat.size n) :=
        mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (Nat.cast_nonneg _)
      _ ≤ (C * (Nat.size n : ℝ) ^ 16) * Real.sqrt (Nat.size n) :=
        mul_le_mul_of_nonneg_right (h n hn) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add' hnonneg (by norm_num)]
        congr 2
        norm_num

end AKS

end
