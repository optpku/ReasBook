/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Analysis.Real.Cardinality
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_2

/-!
# Remark 21.4.6

Some examples of countably infinite sets: `ℤ`, `ℚ`, and the set of all finite bit strings
(represented by `List Bool`). Some examples of uncountable sets: `ℝ` and the set of all
infinite bit strings (represented by `ℕ → Bool`).

Countably infinite means `Set.CountablyInfinite` from Definition 21.4.2 applied to the full set;
uncountable is Mathlib's `Uncountable` class.
-/
@[expose] public section

namespace Shoup

/-- Remark 21.4.6 (1): the set `ℤ` is countably infinite. -/
theorem int_countablyInfinite : (Set.univ : Set ℤ).CountablyInfinite :=
  sorry

/-- Remark 21.4.6 (2): the set `ℚ` is countably infinite. -/
theorem rat_countablyInfinite : (Set.univ : Set ℚ).CountablyInfinite :=
  sorry

/-- Remark 21.4.6 (3): the set of all finite bit strings, represented as `List Bool`, is
countably infinite. -/
theorem list_bool_countablyInfinite : (Set.univ : Set (List Bool)).CountablyInfinite :=
  sorry

/-- Remark 21.4.6 (4): the set `ℝ` is uncountable. -/
theorem real_uncountable : Uncountable ℝ :=
  sorry

/-- Remark 21.4.6 (5): the set of all infinite bit strings, represented as `ℕ → Bool`, is
uncountable. -/
theorem nat_bool_uncountable : Uncountable (ℕ → Bool) :=
  sorry

end Shoup
