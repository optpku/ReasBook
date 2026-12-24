/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap22.Proposition_22_11
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_35

open scoped InnerProductSpace

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A uniformly monotone set-valued operator has a zero set with at most one point. -/
theorem zeros_subsingleton_of_isUniformlyMonotone
    {A : SetValuedOperator H H} {φ : NNReal → EReal} (huniform : A.IsUniformlyMonotone φ) :
    A.zeros.Subsingleton :=
  zeros_subsingleton_of_isStrictlyMonotone huniform.isStrictlyMonotone

/-- A strongly monotone set-valued operator has a zero set with at most one point. -/
theorem zeros_subsingleton_of_isStronglyMonotone
    {A : SetValuedOperator H H} {β : ℝ} (hstrong : A.IsStronglyMonotone β) :
    A.zeros.Subsingleton :=
  zeros_subsingleton_of_isStrictlyMonotone hstrong.isStrictlyMonotone

variable [CompleteSpace H]

/-- Corollary 23.37 (1): let `A : H → 2^H` be maximally monotone and uniformly monotone with a
supercoercive modulus `φ`, meaning `φ t / t → +∞` as `t → +∞`. Then the zero set of `A` is a
singleton. -/
theorem exists_mem_zeros_eq_singleton_of_maximal_of_uniformlyMonotone_supercoerciveModulus
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (φ : NNReal → EReal)
    (huniform : A.IsUniformlyMonotone φ)
    (hsuper :
      Filter.Tendsto (fun t : NNReal ↦ φ t / (t : EReal))
        Filter.atTop (nhds (⊤ : EReal))) :
    ∃ z ∈ A.zeros, A.zeros = {z} := by
  -- Use the Chapter 22 surjectivity result and specialize it at `0`.
  have hrange : A.range = Set.univ :=
    range_eq_univ_of_maximal_of_uniformlyMonotone_supercoerciveModulus_or_stronglyMonotone A hA
      (Or.inl ⟨φ, huniform, hsuper⟩)
  have hzero_range : (0 : H) ∈ A.range := by
    simp [hrange]
  have hzeros_nonempty : A.zeros.Nonempty := by
    rcases (mem_range_iff A 0).1 hzero_range with ⟨z, hz⟩
    exact ⟨z, by simpa using hz⟩
  rcases hzeros_nonempty with ⟨z, hz⟩
  exact ⟨z, hz, (zeros_subsingleton_of_isUniformlyMonotone huniform).eq_singleton_of_mem hz⟩

/-- Corollary 23.37 (2): let `A : H → 2^H` be maximally monotone and strongly monotone. Then the
zero set of `A` is a singleton. -/
theorem exists_mem_zeros_eq_singleton_of_maximal_of_isStronglyMonotone
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) {β : ℝ}
    (hstrong : A.IsStronglyMonotone β) :
    ∃ z ∈ A.zeros, A.zeros = {z} := by
  -- The strong case uses the same surjectivity-to-zero argument.
  have hrange : A.range = Set.univ :=
    range_eq_univ_of_maximal_of_uniformlyMonotone_supercoerciveModulus_or_stronglyMonotone A hA
      (Or.inr ⟨β, hstrong⟩)
  have hzero_range : (0 : H) ∈ A.range := by
    simp [hrange]
  have hzeros_nonempty : A.zeros.Nonempty := by
    rcases (mem_range_iff A 0).1 hzero_range with ⟨z, hz⟩
    exact ⟨z, by simpa using hz⟩
  rcases hzeros_nonempty with ⟨z, hz⟩
  exact ⟨z, hz, (zeros_subsingleton_of_isStronglyMonotone hstrong).eq_singleton_of_mem hz⟩

end SetValuedOperator
