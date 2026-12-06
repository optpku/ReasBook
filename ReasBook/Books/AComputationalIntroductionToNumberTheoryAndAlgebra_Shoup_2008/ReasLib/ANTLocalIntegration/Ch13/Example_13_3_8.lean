/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

/-! Example 13.3.8: multiplication by an extension-ring element is R-linear. -/
@[expose] public section
namespace ANTLocal.Ch13
universe u v
variable {R : Type u} {E : Type v} [CommRing R] [CommRing E] [Algebra R E]

def extensionMultiplication (a : E) : E →ₗ[R] E where
  toFun b := a * b
  map_add' b c := mul_add a b c
  map_smul' c b := by
    simp [Algebra.smul_def, mul_assoc, mul_comm, mul_left_comm]

theorem extensionMultiplication_value (a b : E) :
    extensionMultiplication (R := R) a b = a * b := rfl
end ANTLocal.Ch13
