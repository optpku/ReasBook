/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_18
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_4.DiagonalGeometry

open scoped BigOperators InnerProductSpace Pointwise Set SetValuedOperator

universe u

noncomputable section

namespace SetValuedOperator

section Proposition264OperatorWitness

variable {m : ℕ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "ProductSpace" => lp (fun _ : Fin m ↦ H) 2

/-- Helper for Proposition 26.4: membership in `zer (∑ i, A i)` is equivalent to the existence
of a coordinate witness family whose sum is `0`. -/
theorem mem_zeros_sum_iff_exists_coordinateWitness
    (A : Fin m → SetValuedOperator H H) (x : H) :
    x ∈ (∑ i, A i).zeros ↔
      ∃ u : ProductSpace, (∀ i, u i ∈ A i x) ∧ ∑ i, u i = 0 := by
  constructor
  · intro hx
    -- Expand `zer` into `0 ∈ ∑ i, A i x`, then package the coordinate witnesses in `lp`.
    rw [SetValuedOperator.mem_zeros_iff] at hx
    have hx' : (0 : H) ∈ ∑ i : Fin m, A i x := by
      simpa using hx
    rcases (Set.mem_fintype_sum (f := fun i : Fin m ↦ A i x) (a := (0 : H))).1 hx' with
      ⟨w, hw, hsum⟩
    refine ⟨lpFamily w, ?_, ?_⟩
    · intro i
      simpa using hw i
    · simpa using hsum
  · rintro ⟨u, hu, hsum⟩
    -- Read the `lp` witness back coordinatewise and rebuild membership in the set sum.
    rw [SetValuedOperator.mem_zeros_iff]
    have hx' : (0 : H) ∈ ∑ i : Fin m, A i x :=
      (Set.mem_fintype_sum (f := fun i : Fin m ↦ A i x) (a := (0 : H))).2
        ⟨fun i ↦ u i, hu, by simpa using hsum⟩
    simpa using hx'

end Proposition264OperatorWitness

end SetValuedOperator
