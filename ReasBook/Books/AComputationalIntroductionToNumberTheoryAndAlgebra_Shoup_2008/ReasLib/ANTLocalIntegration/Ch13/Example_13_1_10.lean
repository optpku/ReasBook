/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Module.Pi

/-! Example 13.1.10: the coordinatewise module R^n (source Example 13.2). -/
@[expose] public section
namespace ANTLocal.Ch13
universe u
variable (R : Type u) [CommRing R] (n : ℕ)

def tupleModuleStructure : Module R (Fin n → R) := inferInstance

theorem tuple_operations (x y : Fin n → R) (c : R) (i : Fin n) :
    (x + y) i = x i + y i ∧ (c • x) i = c * x i := by
  exact ⟨rfl, rfl⟩
end ANTLocal.Ch13
