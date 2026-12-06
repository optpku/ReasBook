/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

/-!
# Theorem 13.5.5: a spanning family contains a basis

Shoup, **Theorem 13.5.5** (Theorem 13.18, section 13.5, "Vector spaces and dimension"): if
`{α_i}_{i = 1}^{n}` is a family of elements spanning `V`, then for some subset `J ⊆ {1,…,n}` the
subfamily `{α_j}_{j ∈ J}` is a basis for `V`.

The family is represented by `v : Fin n → V`, its span by `Submodule.span F (Set.range v)`, and the
subset by `J : Finset (Fin n)`. The subfamily basis is a `Basis J F V` whose vectors coincide with
`v` on the included indices. Mathlib already owns the witness construction `Basis.ofSpan` on
`Set.range v` (with `Basis.ofSpan_subset`), so it is stated here as `#check` reuse; the declaration
below is the source's finite-subfamily existence form.
-/

open Module

universe u v

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]

/-- Theorem 13.5.5 (Shoup Theorem 13.18): if a finite family `v : Fin n → V` spans `V`, then
some subfamily indexed by `J : Finset (Fin n)` is a basis for `V`, with basis vectors equal to
the original family at the included indices. -/
theorem exists_basis_subfamily_of_span_range {n : ℕ} (v : Fin n → V)
    (hspan : Submodule.span F (Set.range v) = ⊤) :
    ∃ J : Finset (Fin n), ∃ b : Basis J F V, ∀ j : J, b j = v j := by
      classical
      let B := Basis.ofSpan hspan.ge
      have hmem : ∀ i, ∃ j : Fin n, v j = B i := by
        intro i
        exact Basis.ofSpan_subset hspan.ge (Set.mem_range_self i)
      choose f hf using hmem
      have hinj : Function.Injective f := by
        intro i j h
        apply B.injective
        rw [← hf i, ← hf j, h]
      let J := Finset.univ.filter (fun i => i ∈ Set.range f)
      have hJ : (↑J : Set (Fin n)) = Set.range f := by
        ext i
        simp [J]
      let e : _ ≃ J := (Equiv.ofInjective f hinj).trans (Equiv.setCongr hJ.symm)
      refine ⟨J, B.reindex e, ?_⟩
      intro j
      rw [Basis.reindex_apply]
      have he : f (e.symm j) = (j : Fin n) := by
        have h := congrArg (fun k : J => (k : Fin n)) (e.apply_symm_apply j)
        exact h
      rw [← he, hf]

/-!
Canonical mathlib owner underlying Theorem 13.5.5: the basis of `V` indexed by the elements of a
spanning set, whose index set is a subset of that spanning set.
-/

/-- Companion recording the canonical `Basis.ofSpan` construction: the set-level basis built from
the spanning set `Set.range v` is indexed inside `Set.range v`. -/
theorem span_range_subset_of_spanning {n : ℕ} (v : Fin n → V)
    (hspan : Submodule.span F (Set.range v) = ⊤) :
    Set.range (Basis.ofSpan hspan.ge) ⊆ Set.range v :=
  Basis.ofSpan_subset hspan.ge
