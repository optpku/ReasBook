/-
Authors: Yankun Wang
-/

module
public import Mathlib.LinearAlgebra.AnnihilatingPolynomial
@[expose] public section
open Polynomial

namespace AnnihilatingPolynomial
variable {F A V : Type*} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup V] [Module F V] [Module A V] [IsScalarTower F A V]

/-- A polynomial annihilates the specified sequence under evaluation at τ. -/
def IsGeneratingPolynomial (τ : A) (Ψ : ℕ → V) (g : F[X]) : Prop :=
  (aeval τ g : A) • Ψ = 0

theorem isGeneratingPolynomial_iff_aeval_smul_eq_zero (τ : A) (Ψ : ℕ → V) (g : F[X]) :
    IsGeneratingPolynomial τ Ψ g ↔ (aeval τ g) • Ψ = 0 := Iff.rfl
end AnnihilatingPolynomial
