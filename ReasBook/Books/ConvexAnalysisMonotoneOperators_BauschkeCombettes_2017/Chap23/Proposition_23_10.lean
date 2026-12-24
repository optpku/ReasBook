/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_8

open scoped Pointwise SetValuedOperator

universe u

namespace SetValuedOperator

section Algebraic

/-
The owner abstraction in this file is the Chapter 23 resolvent `J[...]` together with the
Chapter 16 singleton operator `id.toSetValuedOperator`. The basic resolvent identity rewrites `A`
as the set-valued difference `J[A]⁻¹ - Id`, and that algebraic statement genuinely uses
commutative additive cancellation. The operator expression itself typechecks over `[AddGroup H]`,
but the equality is not valid in general noncommutative additive groups.
-/
variable {H : Type u} [AddCommGroup H]

/-- Every set-valued operator is recovered from its resolvent by
`A = J[A]⁻¹ - Id`, formalized in the commutative additive setting as
`A = (J[A])⁻¹ - id.toSetValuedOperator`. -/
theorem eq_inverse_resolvent_sub_id
    (A : SetValuedOperator H H) :
    A = ((J[A])⁻¹ - id.toSetValuedOperator) := by
  ext x u
  constructor
  · intro hu
    rw [Pi.sub_apply, Set.mem_sub]
    refine ⟨x + u, ?_, x, by simp [Function.toSetValuedOperator_apply], ?_⟩
    · rw [mem_inverse_iff, resolvent_def, mem_inverse_iff]
      change x + u ∈ ((id : H → H).toSetValuedOperator x + A x)
      rw [Function.toSetValuedOperator_apply, Set.mem_add]
      exact ⟨x, by simp, u, hu, by abel_nf⟩
    · abel_nf
  · rw [Pi.sub_apply, Set.mem_sub]
    rintro ⟨y, hy, z, hz, huz⟩
    rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hz
    subst z
    rw [mem_inverse_iff, resolvent_def, mem_inverse_iff] at hy
    change y ∈ ((id : H → H).toSetValuedOperator x + A x) at hy
    rw [Function.toSetValuedOperator_apply, Set.mem_add] at hy
    rcases hy with ⟨z, hz, v, hv, hyv⟩
    rw [Set.mem_singleton_iff] at hz
    subst z
    have hyvx : y - x = v := by
      rw [← hyv]
      change x + v - x = v
      abel_nf
    have huv : u = v := by
      calc
        u = y - x := by simpa using huz.symm
        _ = v := hyvx
    simpa [huv] using hv

/-- If `T : D → H` realizes the restricted resolvent `J[A]` through
`J[A] = ofFunction D T`, then `A = T⁻¹ - Id`, formalized as
`A = ((ofFunction D T)⁻¹ - id.toSetValuedOperator)` in the same commutative additive setting. -/
theorem eq_sub_id_inverse_ofFunction_of_resolvent_eq_ofFunction
    (A : SetValuedOperator H H) (D : Set H)
    (T : D → H) (hJ : J[A] = ofFunction D T) :
    A = ((ofFunction D T)⁻¹ - id.toSetValuedOperator) := by
  calc
    A = ((J[A])⁻¹ - id.toSetValuedOperator) := eq_inverse_resolvent_sub_id A
    _ = ((ofFunction D T)⁻¹ - id.toSetValuedOperator) := by rw [hJ]

end Algebraic

section Hilbert

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Proposition 23.10 (1): let `A : H → 2^H` satisfy `dom A ≠ ∅`, set
`D = ran (Id + A)`, and let `T : D → H` realize the restricted resolvent `J[A]` through
`J[A] = ofFunction D T`. Then `A = T⁻¹ - Id`, formalized as
`A = ((ofFunction D T)⁻¹ - id.toSetValuedOperator)`. -/
theorem eq_inverse_restrictedResolvent_sub_id
    [CompleteSpace H]
    (A : SetValuedOperator H H) (hdom : A.dom.Nonempty) (D : Set H)
    (hD : D = (((id : H → H).toSetValuedOperator + A).range))
    (T : D → H) (hJ : J[A] = ofFunction D T) :
    A = ((ofFunction D T)⁻¹ - id.toSetValuedOperator) :=
  eq_sub_id_inverse_ofFunction_of_resolvent_eq_ofFunction A D T hJ

/-- If `T : D → H` realizes the restricted resolvent `J[A]` through
`J[A] = ofFunction D T`, then `A` is monotone if and only if `T` is firmly nonexpansive on
`D`. -/
theorem isMonotone_iff_firmlyNonexpansiveOn_of_resolvent_eq_ofFunction
    (A : SetValuedOperator H H) (D : Set H)
    (T : D → H) (hJ : J[A] = ofFunction D T) :
    A.IsMonotone ↔ FirmlyNonexpansiveOn D T := by
  rw [eq_sub_id_inverse_ofFunction_of_resolvent_eq_ofFunction A D T hJ]
  -- Proposition 23.8 needs `D.Nonempty`, so split on that side condition and
  -- prove the empty-domain branch directly.
  by_cases hD : D.Nonempty
  · simpa using (firmlyNonexpansiveOn_iff_isMonotone_sub_id_inverse_ofFunction D hD T).symm
  · constructor
    · intro _
      -- Firm nonexpansiveness is vacuous when `D` has no points.
      intro x y
      exact False.elim (hD ⟨x, x.2⟩)
    · intro _
      -- Monotonicity is also vacuous because inverse fibers of `ofFunction D T` are empty.
      rw [SetValuedOperator.isMonotone_iff]
      intro x u y v hxu _
      rcases (mem_sub_id_inverse_ofFunction_iff D T).1 hxu with ⟨hxuD, _⟩
      exact False.elim (hD ⟨x + u, hxuD⟩)

/-- Proposition 23.10 (2): let `A : H → 2^H` satisfy `dom A ≠ ∅`, set
`D = ran (Id + A)`, and let `T : D → H` realize the restricted resolvent `J[A]` through
`J[A] = ofFunction D T`. Then `A` is monotone if and only if `T` is firmly nonexpansive on
`D`. -/
theorem isMonotone_iff_firmlyNonexpansiveOn_restrictedResolvent
    [CompleteSpace H]
    (A : SetValuedOperator H H) (hdom : A.dom.Nonempty) (D : Set H)
    (hD : D = (((id : H → H).toSetValuedOperator + A).range))
    (T : D → H) (hJ : J[A] = ofFunction D T) :
    A.IsMonotone ↔ FirmlyNonexpansiveOn D T :=
  isMonotone_iff_firmlyNonexpansiveOn_of_resolvent_eq_ofFunction A D T hJ

/-- If `T : D → H` realizes the restricted resolvent `J[A]` through
`J[A] = ofFunction D T`, then `A` is maximally monotone if and only if `T` is firmly
nonexpansive on `D` and `D = H`, formalized as `D = Set.univ`. -/
theorem maximal_iff_firmlyNonexpansiveOn_and_univ_of_resolvent_eq
    [CompleteSpace H]
    (A : SetValuedOperator H H) (D : Set H)
    (T : D → H) (hJ : J[A] = ofFunction D T) :
    Maximal IsMonotone A ↔ FirmlyNonexpansiveOn D T ∧ D = Set.univ := by
  have hrange : ((id : H → H).toSetValuedOperator + A).range = D := by
    rw [eq_sub_id_inverse_ofFunction_of_resolvent_eq_ofFunction A D T hJ]
    exact range_id_add_sub_id_inverse_ofFunction D T
  -- Minty's theorem: a monotone operator is maximal exactly when `Id + A` is surjective.
  rw [← isMonotone_iff_firmlyNonexpansiveOn_of_resolvent_eq_ofFunction A D T hJ, ← hrange]
  exact ⟨fun hmax ↦ ⟨hmax.1, (maximal_iff_range_id_add_eq_univ A hmax.1).1 hmax⟩,
    fun h ↦ (maximal_iff_range_id_add_eq_univ A h.1).2 h.2⟩

/-- Proposition 23.10 (3): let `A : H → 2^H` satisfy `dom A ≠ ∅`, set
`D = ran (Id + A)`, and let `T : D → H` realize the restricted resolvent `J[A]` through
`J[A] = ofFunction D T`. Then `A` is maximally monotone if and only if `T` is firmly
nonexpansive on `D` and `D = H`, formalized as `D = Set.univ`. -/
theorem maximal_iff_firmlyNonexpansiveOn_restrictedResolvent_and_univ
    [CompleteSpace H]
    (A : SetValuedOperator H H) (hdom : A.dom.Nonempty) (D : Set H)
    (hD : D = (((id : H → H).toSetValuedOperator + A).range))
    (T : D → H) (hJ : J[A] = ofFunction D T) :
    Maximal IsMonotone A ↔ FirmlyNonexpansiveOn D T ∧ D = Set.univ :=
  maximal_iff_firmlyNonexpansiveOn_and_univ_of_resolvent_eq A D T hJ

end Hilbert

end SetValuedOperator
