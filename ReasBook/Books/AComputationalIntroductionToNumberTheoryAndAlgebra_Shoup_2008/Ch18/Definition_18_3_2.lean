/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Definition 18.3.2: the dual space

For a field `F` and an `F`-vector space `V`, the dual space `𝒟_F(V)`
consists of all `F`-linear maps `V → F`. It is the mathlib type
`Module.Dual F V = V →ₗ[F] F`, which carries the `F`-vector-space structure
given by the pointwise operations on linear maps. Following the source, the
elements of the dual space are called projections.
-/

public section

universe u v

variable (F : Type u) (V : Type v) [Field F] [AddCommGroup V] [Module F V]

/-
`Definition 18.3.2` (the dual space): the dual space `𝒟_F(V)` of an
`F`-vector space `V` consists of all `F`-linear maps from `V` into `F`,
canonically `Module.Dual F V = V →ₗ[F] F`, which is an `F`-vector space under
the pointwise operations. The source calls its elements projections; no Lean
alias for `Module.Dual` is introduced. -/
#check (Module.Dual F V : Type (max u v))
#check (inferInstance : AddCommGroup (V →ₗ[F] F))
#check (inferInstance : Module F (V →ₗ[F] F))

end
