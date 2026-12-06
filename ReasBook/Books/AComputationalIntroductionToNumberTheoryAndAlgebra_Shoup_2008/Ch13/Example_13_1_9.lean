/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod

/-!
Example 13.1.9: if `M₁, …, M_k` are `R`-modules, then so is their direct product
`M₁ × ⋯ × M_k`, where addition and scalar multiplication are defined component-wise; if
`M = M₁ = ⋯ = M_k`, this product is written `M^{×k}`.

In Lean the finite product `M₁ × ⋯ × M_k` is the family-indexed product `(i : Fin k) → M i`
(equivalently `Fin k → M`), and `M^{×k}` is the constant family `fun _ : Fin k ↦ M`. Mathlib
owns the module structure through `Pi.module` (and `Pi.Function.module` for the constant
family), and the component-wise operations through `Pi.add_apply` and `Pi.smul_apply`,
specialized here to a commutative ring `R` and factors with `[AddCommGroup _] [Module R _]`.
No new instance is registered.
-/

-- The module structure on the finite direct product `(i : Fin k) → M i`.
#check @Pi.module
-- The module structure on the common-module product `M^{×k}`, i.e. `fun _ : Fin k ↦ M`.
#check @Pi.Function.module

-- Component-wise addition and scalar multiplication on the direct product.
#check @Pi.add_apply
#check @Pi.smul_apply

-- The binary specialization `M × N`, the `k = 2` case.
#check @Prod.instModule
