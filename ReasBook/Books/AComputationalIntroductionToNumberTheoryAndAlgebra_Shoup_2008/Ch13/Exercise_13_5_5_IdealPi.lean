/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Componentwise reduction modulo an ideal and the power `I^{×n}`

For a commutative ring `R`, an ideal `I ⊆ R` and a natural number `n`, the submodule
`I^{×n} = I • (Fin n → R)` of `R^{×n} = Fin n → R` consists of the vectors all of whose
coordinates lie in `I`. It is the kernel of the componentwise reduction map
`Fin n → R →ₗ[R] Fin n → R ⧸ I`.

This module owns the concrete reduction map `idealPi` and the bridge lemmas relating its kernel
to the submodule of vectors with coordinates in `I`, so that later files can reuse the
construction without importing the source-facing exercise file.
-/

public section

universe u

open Submodule LinearMap

namespace CoordinatewiseIdealPower

variable {R : Type u} [CommRing R]

/-- The componentwise reduction map `R^{×n} → (R ⧸ I)^{×n}`, sending `x` to the family of
residues `fun i ↦ x i mod I`. -/
def idealPi (I : Ideal R) (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R ⧸ I) :=
  LinearMap.pi fun i ↦ (I.mkQ).comp (LinearMap.proj i)

/-- A vector lies in the kernel of `idealPi I n` iff every one of its coordinates lies in `I`. -/
theorem mem_ker_idealPi {n : ℕ} (I : Ideal R) (x : Fin n → R) :
    x ∈ LinearMap.ker (idealPi I n) ↔ ∀ i, x i ∈ I :=
  sorry

/-- The two descriptions of `I^{×n}` agree: the kernel of the reduction map `idealPi I n` is the
submodule `Submodule.span R (I : Set R) • ⊤` of `R^{×n}`, i.e. `I • R^{×n}`. -/
theorem ker_idealPi_eq_ideal_smul {n : ℕ} (I : Ideal R) :
    LinearMap.ker (idealPi I n) =
      Submodule.span R (I : Set R) • (⊤ : Submodule R (Fin n → R)) :=
  sorry

/-- The canonical description of the power submodule `I^{×n}`: the vectors whose coordinates
all lie in `I`. -/
theorem ideal_smul_top_eq_pi {n : ℕ} (I : Ideal R) :
    Submodule.span R (I : Set R) • (⊤ : Submodule R (Fin n → R)) =
      Submodule.pi Set.univ (fun _ : Fin n ↦ I) :=
  sorry

/-- Concrete membership form of `I^{×n}`: `Submodule.span R (I : Set R) • ⊤` consists exactly of
the vectors with all coordinates in `I`. -/
theorem mem_ideal_smul_top {n : ℕ} (I : Ideal R) (x : Fin n → R) :
    x ∈ Submodule.span R (I : Set R) • (⊤ : Submodule R (Fin n → R)) ↔ ∀ i, x i ∈ I :=
  sorry

variable [Nontrivial R]

end CoordinatewiseIdealPower
