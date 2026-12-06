/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Set.Restrict

/-!
# Exercise 13.4.1: a subfamily of a linearly independent family is linearly independent

Shoup, **Exercise 13.4.1** (Shoup, Exercise 13.14, Chapter 13, §13.4 "Linear independence and
bases"): let `M` be an `R`-module and suppose `{α_i}_{i = 1}^n` is a linearly independent family
of elements of `M`. Then for every `J ⊆ {1, …, n}` the subfamily `{α_j}_{j ∈ J}` is also linearly
independent.

In Lean the whole family is `v : ι → M`, the index subset is `J : Set ι`, and the subfamily is the
restricted family `J.restrict v = fun j : J ↦ v j`. The source's independence hypothesis
`LinearIndependent R v` on the whole family restricts to `LinearIndependent R (J.restrict v)`. This
is exactly the mathematics of the canonical owners `LinearIndependent.comp` (reindexing a linearly
independent family along an injective map, here `Subtype.val`) and its set-indexed counterpart
`LinearIndepOn.mono`; the trailing `#check` block records that route. The source's finite index set
`{1, …, n}` is expressed through a general index type `ι` with `J : Set ι`, which is the canonical
mathlib level and preserves the source's "subfamily over a subset of the index set".
-/

public section

universe u v w

variable {R : Type u} {M : Type v} {ι : Type w}
variable [Semiring R] [AddCommMonoid M] [Module R M]

namespace LinearIndependent

/-- Exercise 13.4.1 (Shoup, Exercise 13.14, §13.4): if `{α_i}_{i = 1}^n` is a linearly independent
family of elements of an `R`-module `M`, then for every index subset `J ⊆ {1, …, n}` the subfamily
`{α_j}_{j ∈ J}` is also linearly independent. In Lean the whole family is `v : ι → M`, the subset
is `J : Set ι`, and the subfamily is `J.restrict v`. -/
theorem exercise_13_4_1 {v : ι → M} (hv : LinearIndependent R v) (J : Set ι) :
    LinearIndependent R (J.restrict v) :=
  hv.comp _ Subtype.val_injective

end LinearIndependent

end

/-!
Canonical owners consumed by this item:

* `LinearIndependent.comp` — the injective-reindexing owner: a linearly independent family stays
  linearly independent after composing with an injective map; the source theorem is the
  `Subtype.val` instance of this owner.
* `LinearIndepOn.mono` — the set-indexed equivalent owner: independence on a set restricts to any
  subset.
* `linearIndependent_restrict_iff` and `Set.restrict_eq` — the bridge identifying `J.restrict v`
  with `v ∘ Subtype.val` and with `LinearIndepOn R v J`.
* `Subtype.val_injective` and `Set.inclusion_injective` — the injectivity inputs feeding `comp`
  and `mono`.
-/

#check @LinearIndependent.comp
#check @LinearIndepOn.mono
#check @linearIndependent_restrict_iff
#check @Subtype.val_injective
#check @Set.inclusion_injective
