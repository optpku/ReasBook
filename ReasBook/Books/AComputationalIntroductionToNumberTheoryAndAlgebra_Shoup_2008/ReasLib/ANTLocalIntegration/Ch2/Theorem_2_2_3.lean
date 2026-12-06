/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.ModEq
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_2_3_Representative

/-!
# Theorem 2.2.3: the unique representative of a congruence class in an interval

For `a n : ℤ` with `0 < n`, the integer `a % n` is the unique `z` with
`z ≡ a [ZMOD n]` and `0 ≤ z < n`. More generally, for every `x : ℝ` there is a unique
`z : ℤ` with `z ∈ Set.Ico x (x + n)` and `z ≡ a [ZMOD n]`; this representative is the
explicitly computed integer `Int.ModEq.residue n a x`.

The source's `z := a mod n` is the canonical integer remainder `Int.emod`; the
representative in `[x, x + n)` is obtained by shifting the canonical remainder of
`a - ⌊x⌋` back to the interval origin. The congruence relation is the canonical owner
`Int.ModEq`.
-/

public section

namespace Int.ModEq

/-- Theorem 2.2.3 (2). For `a, n : ℤ` with `0 < n` and every `x : ℝ`, there exists a unique
integer `z ∈ [x, x + n)` with `z ≡ a [ZMOD n]`, namely `z = residue n a x`. -/
theorem existsUnique_residue (x : ℝ) (a : ℤ) {n : ℤ} (hn : 0 < n) :
    ∃! z : ℤ, (z : ℝ) ∈ Set.Ico x (x + n) ∧ z ≡ a [ZMOD n] :=
  ⟨residue n a x, ⟨residue_mem_interval n a x hn, residue_modEq n a x hn⟩,
    fun _ hz ↦ eq_residue_of_mem_interval_and_modEq n a x hn hz.1 hz.2⟩

/-- Theorem 2.2.3 (1). For `a, n : ℤ` with `0 < n`, there exists a unique integer `z` with
`z ≡ a [ZMOD n]` and `0 ≤ z ∧ z < n`, namely `z = a % n`. -/
theorem existsUnique_emod (a : ℤ) {n : ℤ} (hn : 0 < n) :
    ∃! z : ℤ, 0 ≤ z ∧ z < n ∧ z ≡ a [ZMOD n] := by
  obtain ⟨z, hz, hu⟩ := existsUnique_residue 0 a hn
  have aux (b : ℤ) : (b : ℝ) ∈ Set.Ico 0 (0 + (n : ℝ)) ↔ 0 ≤ b ∧ b < n := by
    simp only [zero_add, Set.mem_Ico]
    norm_cast
  exact ⟨z, ⟨(aux z).mp hz.1 |>.1, (aux z).mp hz.1 |>.2, hz.2⟩,
    fun y hy ↦ hu y ⟨(aux y).mpr ⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩

/-- The canonical representative `a % n` is exactly the interval representative based at
the origin. -/
theorem residue_zero_eq_emod (n a : ℤ) (hn : 0 < n) :
    residue n a 0 = a % n := by
  simp [residue_eq_ceil_add_emod]

end Int.ModEq
