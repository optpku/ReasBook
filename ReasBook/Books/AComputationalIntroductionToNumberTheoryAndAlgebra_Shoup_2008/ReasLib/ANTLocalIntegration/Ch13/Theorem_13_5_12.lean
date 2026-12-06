/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Theorem 13.5.12: dimension of a quotient space

Shoup, **Theorem 13.5.12** (printed as Theorem 13.24, Chapter 13, §13.5 "Vector spaces and
dimension"): if `V` is a finite dimensional vector space over a field `F` and `W` is a subspace
of `V`, then the quotient space `V ⧸ W` is finite dimensional and
`dim_F (V ⧸ W) = dim_F V - dim_F W`.

The canonical owners are `Submodule.finrank_quotient` for the dimension equation and
`FiniteDimensional.finiteDimensional_quotient` for the finiteness instance.
-/

universe u

namespace Ch13

@[expose] public section

/-- Theorem 13.5.12: If `V` is a finite dimensional vector space over `F` and `W` is a subspace
of `V`, then `dim_F (V ⧸ W) = dim_F V - dim_F W`. -/
theorem theorem_13_5_12_finrank_quotient (F : Type u) [Field F]
    (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (W : Submodule F V) :
    Module.finrank F (V ⧸ W) = Module.finrank F V - Module.finrank F W := W.finrank_quotient

/-- Theorem 13.5.12 (1): If `V` is a finite dimensional vector space over `F` and `W` is a
subspace of `V`, then the quotient space `V ⧸ W` is finite dimensional over `F`.

This fact is also available by typeclass inference via
`FiniteDimensional.finiteDimensional_quotient`; this declaration records it explicitly. -/
theorem theorem_13_5_12_finiteDimensional_quotient (F : Type u) [Field F]
    (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (W : Submodule F V) :
    FiniteDimensional F (V ⧸ W) := by infer_instance

end

end Ch13
