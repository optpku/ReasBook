/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

/-!
# Theorem 13.5.7: dimension of a subspace

Shoup, **Theorem 13.5.7** (Theorem 13.23, section 13.5, "Vector spaces and dimension"): let
`V` be a finite dimensional vector space over a field `F` and let `W` be a subspace of `V`.
Then `W` is also finite dimensional with `dim_F W ≤ dim_F V`, and moreover
`dim_F W = dim_F V` if and only if `W = V`.

The subspace `W` is a `Submodule K V`, the dimension `dim_F` is `Module.finrank K`, and the equality
`W = V` is the submodule equality `W = ⊤`. The two ingredients are mathlib's
`Submodule.finrank_le` and `Submodule.eq_top_of_finrank_eq`; the labeled statement packages them for
this source item.
-/

universe u v

namespace Submodule

variable {K : Type u} {V : Type v}
variable [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Theorem 13.5.7 (1) (Shoup Theorem 13.23): a subspace `W` of a finite dimensional `K`-vector
space `V` is finite dimensional. -/
theorem submodule_finiteDimensional (W : Submodule K V) : FiniteDimensional K W :=
  by infer_instance

/-- Theorem 13.5.7 (2) (Shoup Theorem 13.23): a subspace `W` of a finite dimensional `K`-vector
space `V` satisfies `Module.finrank K W ≤ Module.finrank K V`. -/
theorem submodule_finrank_le (W : Submodule K V) :
    Module.finrank K W ≤ Module.finrank K V :=
  Submodule.finrank_le W

/-- Theorem 13.5.7 (3) (Shoup Theorem 13.23): a subspace `W` of a finite dimensional `K`-vector
space `V` has `Module.finrank K W = Module.finrank K V` if and only if `W = V`, i.e. `W = ⊤`. -/
theorem submodule_finrank_eq_iff_eq_top (W : Submodule K V) :
    Module.finrank K W = Module.finrank K V ↔ W = ⊤ :=
  by
    constructor
    · exact Submodule.eq_top_of_finrank_eq
    · rintro rfl
      exact finrank_top K V

end Submodule
