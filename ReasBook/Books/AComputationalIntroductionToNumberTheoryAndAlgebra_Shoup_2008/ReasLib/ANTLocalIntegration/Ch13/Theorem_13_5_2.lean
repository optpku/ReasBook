/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Theorem 13.5.2: a spanning tuple contains a basis

Shoup, **Theorem 13.5.2** (Theorem 13.18, section 13.5, "Vector spaces and dimension"): if
`{α_i}_{i = 1}^{n}` is a family of elements of the `K`-vector space `V` that spans `V`, then for
some subset `J ⊆ {1, …, n}` the subfamily `{α_j}_{j ∈ J}` is a basis for `V`.

The family is represented by `v : Fin n → V`, spanning by
`Submodule.span K (Set.range v) = ⊤`, the subset `J` by a `Finset (Fin n)`, and `J` is coerced to
the index type of the basis `Module.Basis J K V`. The literal-subfamily equation
`∀ j : J, b j = v j` is the bridge from mathlib's `Module.Basis.ofSpan` (a basis indexed by
elements of `Set.range v`) to the enumerated subfamily.
-/

universe u v

namespace Ch13

open Module

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Theorem 13.5.2 (Shoup Theorem 13.18): a spanning tuple `v : Fin n → V` has a subfamily
indexed by some `J : Finset (Fin n)` which is a basis of `V`, and whose vectors are literally
`v j`. -/
theorem spanning_subfamily_basis {n : ℕ} (v : Fin n → V)
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    ∃ J : Finset (Fin n), ∃ b : Module.Basis J K V, ∀ j : J, b j = v j :=
  by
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

end Ch13
