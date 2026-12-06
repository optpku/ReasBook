/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_4_1
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Uniqueness of coordinates in a basis (Remark 14.4.5)

Shoup, §14.2 "Matrices and linear maps", **Remark 14.4.5**: let `M` be an `R`-module and let
`S = {α_i}_{i = 1}^m` be a basis for `M`, with `m > 0`. By Theorem 13.4.1 (printed 13.14), every
`α ∈ M` can be written uniquely as `c_1 α_1 + ⋯ + c_m α_m` with all `c_i ∈ R`.

The remark introduces no new object; it cites the unique-coordinate clause of Theorem 13.4.1,
owned in this repository by `Module.Basis.exists_unique_basis_coefficients`. The source's
side note `m > 0` only supplies a nonempty basis; it is not needed for existence or uniqueness
of the coefficient tuple, so it is recorded here in the prose and not imposed as a hypothesis.
-/

public section

universe u v

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

namespace Module.Basis

/-- Remark 14.4.5. For a basis `b : Basis (Fin m) R M` of an `R`-module `M`, every `α ∈ M` is
uniquely of the form `c_1 α_1 + ⋯ + c_m α_m` with `c_i ∈ R`: there is exactly one coefficient
tuple `c : Fin m → R` with `∑ i, c i • b i = α`. This is the uniqueness statement of Theorem
13.4.1 (printed 13.14), checked here in full. -/
theorem existsUnique_coefficients_of_basis (b : Module.Basis (Fin m) R M) (α : M) :
    ∃! c : Fin m → R, ∑ i, c i • b i = α :=
  exists_unique_basis_coefficients b α

end Module.Basis

end
