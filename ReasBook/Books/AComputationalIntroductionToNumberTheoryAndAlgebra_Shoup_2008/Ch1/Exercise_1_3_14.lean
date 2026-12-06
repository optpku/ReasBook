/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Harmonic.Int
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Exercise 1.3.14

Let `n ∈ ℤ` with `n > 1`. Then the partial harmonic sum `∑_{i = 1}^{n} 1 / i` is not an integer.

The sum runs over the contiguous index set `Finset.Icc 1 n`, so the index is taken as `n : ℕ` with
`2 ≤ n`. Mathlib's `harmonic_not_int` states that the ℚ-valued harmonic number `harmonic n` is never
an integer for `2 ≤ n`; `harmonic_eq_sum_Icc` (in `Mathlib.NumberTheory.Harmonic.Bounds`)
identifies it with the explicit sum `∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹`, giving the source's
summation form.
-/

/-
Exercise 1.3.14: for `n : ℕ` with `2 ≤ n`, the partial harmonic sum
`∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹` is not an integer, i.e. `Rat.isInt` is false on it.

This is Mathlib's `harmonic_not_int` rewritten along `harmonic_eq_sum_Icc` to the source's explicit
summation form; it is recorded here as a check and not redeclared.
-/
#check (fun {n : ℕ} (hn : 2 ≤ n) =>
    (harmonic_eq_sum_Icc (n := n)).symm ▸ harmonic_not_int hn :
  ∀ {n : ℕ}, 2 ≤ n → ¬ (∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹).isInt)
