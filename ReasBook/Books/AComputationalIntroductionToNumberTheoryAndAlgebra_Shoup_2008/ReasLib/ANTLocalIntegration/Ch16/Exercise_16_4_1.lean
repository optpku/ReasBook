/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Algebra.Operations
@[expose] public section
namespace ANTLocal.Ch16
def multiplicationLinearMap {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (a : E) : E →ₗ[R] E where
  toFun b := a * b
  map_add' := by intro x y; exact mul_add a x y
  map_smul' := by intro r b; exact Algebra.mul_smul_comm r a b
theorem multiplicationLinearMap_apply {R E : Type*} [CommRing R] [Ring E]
    [Algebra R E] (a b : E) : multiplicationLinearMap (R := R) a b = a * b := rfl
end ANTLocal.Ch16
