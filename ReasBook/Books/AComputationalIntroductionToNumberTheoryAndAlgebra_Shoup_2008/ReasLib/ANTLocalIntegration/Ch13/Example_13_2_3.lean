/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.Ideal.Span

/-! Example 13.2.3: ideals of a commutative ring are precisely its submodules over itself. -/
@[expose] public section
namespace ANTLocal.Ch13
universe u
variable {R : Type u} [CommRing R]

def idealAsSubmodule (I : Ideal R) : Submodule R R := I

theorem ideal_span_is_module_span (s : Set R) :
    (Ideal.span s : Submodule R R) = Submodule.span R s := by
  rfl

theorem principal_ideal_membership (a x : R) :
    x ∈ Ideal.span ({a} : Set R) ↔ ∃ c : R, x = c * a := by
  sorry
end ANTLocal.Ch13
