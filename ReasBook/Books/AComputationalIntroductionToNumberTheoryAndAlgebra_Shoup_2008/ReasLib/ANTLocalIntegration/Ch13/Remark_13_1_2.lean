/-
Authors: Yankun Wang
-/

module
public import Mathlib

/-! Remark 13.1.2, source §13.1: the four module axioms and the two additive maps. -/
@[expose] public section
namespace ANTLocal.Ch13
universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]

/-- The source's scalar multiplication axioms, before a module structure is bundled. -/
def scalarActionAxioms (μ : R → M → M) : Prop :=
  (∀ c d x, μ c (μ d x) = μ (c * d) x) ∧
  (∀ c d x, μ (c + d) x = μ c x + μ d x) ∧
  (∀ c x y, μ c (x + y) = μ c x + μ c y) ∧
  (∀ x, μ 1 x = x)

variable [Module R M]
theorem canonical_scalarActionAxioms :
    scalarActionAxioms (fun (c : R) (x : M) => c • x) := by
  sorry

/-- Holding the scalar fixed gives a homomorphism of the additive group of M. -/
def fixedScalarAddHom (c : R) : M →+ M where
  toFun x := c • x
  map_zero' := smul_zero c
  map_add' x y := smul_add c x y

/-- Holding the vector fixed gives a homomorphism from the additive group of R. -/
def fixedVectorAddHom (x : M) : R →+ M where
  toFun c := c • x
  map_zero' := zero_smul R x
  map_add' c d := add_smul c d x

theorem unambiguous_scalar_product (c d : R) (x : M) :
    c • (d • x) = (c * d) • x := by
  exact (mul_smul c d x).symm
end ANTLocal.Ch13
