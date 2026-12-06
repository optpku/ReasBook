/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/-!
# Remark 13.5.3: finite dimensional spaces are isomorphic iff they have the same dimension

Shoup, **Remark 13.5.3** (section 13.5, "Vector spaces and dimension"): *"Thus, two finite
dimensional vector spaces are isomorphic if and only if they have the same dimension."*

This summarizes Theorem 13.26 (which runs the argument for an injective linear map `F : V ⟶ V'`
together with a surjective `G : V' ⟶ V`) as a symmetric criterion over the fixed field `F`: for
finite dimensional `F`-vector spaces `V` and `V'`, the existence of a linear isomorphism
`V ≃ₗ[F] V'` is equivalent to the equality of their dimensions,
`Module.finrank F V = Module.finrank F V'`.

The criterion is owned verbatim by the canonical mathlib dimension API, generalized from a field
to a `Semiring R` with `StrongRankCondition R` and free, finite modules:
`FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq` is the biconditional, with
`FiniteDimensional.nonempty_linearEquiv_of_finrank_eq` giving the direction
equal dimension ⟹ isomorphic and `LinearEquiv.finrank_eq` giving
isomorphic ⟹ equal dimension. The source-facing entry below records the biconditional as a named
declaration; the `#check` block lists the canonical owners that later files consume.
-/

universe u v w

variable {K : Type u} {V : Type v} {V' : Type w}
variable [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Remark 13.5.3: two finite dimensional vector spaces over a field (here a `DivisionRing` `K`)
are isomorphic exactly when they have the same dimension, i.e. `Nonempty (V ≃ₗ[K] V')` holds if and
only if `Module.finrank K V = Module.finrank K V'`. This is the source-facing bridge recording the
criterion through the canonical mathlib owner
`FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq`. -/
theorem remark_13_5_3_isomorphic_iff_finrank_eq [Module.Finite K V] [Module.Finite K V'] :
    Nonempty (V ≃ₗ[K] V') ↔ Module.finrank K V = Module.finrank K V' :=
  FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq

/-
Remark 13.5.3: canonical mathlib owners of the criterion. In the source's field setting `K` is
a `Field`; then `StrongRankCondition K` and `Module.Free K _` are automatic. The biconditional,
its two directions, and the choice-companion are respectively:
-/
section

variable [Module.Finite K V] [Module.Finite K V']

#check (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq (R := K) (M := V) (M' := V') :
  Nonempty (V ≃ₗ[K] V') ↔ Module.finrank K V = Module.finrank K V')

#check ((FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := K) (M := V) (M' := V'))
    : (Module.finrank K V = Module.finrank K V') → Nonempty (V ≃ₗ[K] V'))

#check (fun f : V ≃ₗ[K] V' ↦ (LinearEquiv.finrank_eq f :
  Module.finrank K V = Module.finrank K V'))

#check ((LinearEquiv.ofFinrankEq (R := K) (M := V) (M' := V')) :
    (Module.finrank K V = Module.finrank K V') → V ≃ₗ[K] V')

end
