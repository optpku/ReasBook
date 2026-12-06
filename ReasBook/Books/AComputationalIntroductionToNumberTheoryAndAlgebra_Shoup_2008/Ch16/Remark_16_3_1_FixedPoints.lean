/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule

/-!
# Fixed subalgebras of algebra endomorphisms

For a commutative semiring `R`, a semiring `E` that is an `R`-algebra, and an `R`-algebra
endomorphism `ρ : E →ₐ[R] E`, this module defines the subalgebra of `E` fixed by `ρ`, with
carrier `{α : E | ρ α = α}`, together with its normal form, membership, and module-layer bridges.
The construction delegates to the canonical owner `AlgHom.equalizer ρ (AlgHom.id R E)`.
-/

namespace AlgHom

@[expose] public section

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- The subalgebra `S := {α ∈ E : ρ α = α}` of an `R`-algebra `E` associated with an `R`-algebra
endomorphism `ρ : E →ₐ[R] E`, i.e. the subalgebra of `E` fixed by `ρ`. It is defined as the
equalizer `AlgHom.equalizer ρ (AlgHom.id R E)`. -/
public def fixedSubalgebra (ρ : E →ₐ[R] E) : Subalgebra R E :=
  AlgHom.equalizer ρ (AlgHom.id R E)

/-- Normal form: the fixed subalgebra of `ρ` is the equalizer of `ρ` with the identity
`AlgHom.id R E`. -/
public theorem fixedSubalgebra_eq_equalizer (ρ : E →ₐ[R] E) :
    fixedSubalgebra ρ = AlgHom.equalizer ρ (AlgHom.id R E) := by rfl

/-- An element `α : E` lies in the fixed subalgebra of `ρ` if and only if `ρ α = α`, so the carrier
of `fixedSubalgebra ρ` is the source set `{α ∈ E : ρ α = α}`. -/
public theorem mem_fixedSubalgebra (ρ : E →ₐ[R] E) (α : E) :
    α ∈ fixedSubalgebra ρ ↔ ρ α = α := by rfl

/-- Cross-layer bridge: under `Subalgebra.toSubmodule`, the fixed subalgebra of `ρ` is the fixed
submodule of the underlying linear map `ρ : E →ₗ[R] E`. -/
public theorem fixedSubalgebra_toSubmodule (ρ : E →ₐ[R] E) :
    Subalgebra.toSubmodule (fixedSubalgebra ρ) =
      LinearMap.fixedSubmodule (ρ : E →ₗ[R] E) := by
  ext x
  rfl

end

end AlgHom
