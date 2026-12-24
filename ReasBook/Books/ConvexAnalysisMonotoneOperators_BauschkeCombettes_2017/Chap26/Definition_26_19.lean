/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_20

open scoped InnerProductSpace

universe u

namespace ERealFunction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definition 26.19: for `f ∈ Γ₀(H)` and a maximally monotone operator `B : H → 2^H`, the
associated variational inequality problem is the set of points `x` for which there exists
`u ∈ B x` such that `∀ y ∈ H, ⟪x - y, u⟫ + f(x) ≤ f(y)`. -/
def variationalInequalityProblem
    (f : H → Set.Ioi (⊥ : EReal)) (B : SetValuedOperator H H) :
    Set H :=
  {x | ∃ u ∈ B x, ∀ y : H, (⟪x - y, u⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal)}

/-- Membership in `variationalInequalityProblem f B` is exactly the textbook existence of a
pointwise `B x` certificate satisfying the variational inequality against every `y`. -/
@[simp] theorem mem_variationalInequalityProblem_iff
    (f : H → Set.Ioi (⊥ : EReal)) (B : SetValuedOperator H H) (x : H) :
    x ∈ variationalInequalityProblem f B ↔
      ∃ u ∈ B x, ∀ y : H, (⟪x - y, u⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal) := Iff.rfl

/-- `variationalInequalityProblem f B` is exactly the set of points admitting a witness
`u ∈ B x` that satisfies the source variational inequality against every `y`. -/
theorem variationalInequalityProblem_eq
    (f : H → Set.Ioi (⊥ : EReal)) (B : SetValuedOperator H H) :
    variationalInequalityProblem f B =
      {x | ∃ u ∈ B x, ∀ y : H, (⟪x - y, u⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal)} := rfl

end ERealFunction
