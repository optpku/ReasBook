/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Example 13.2.5: restrict scalars on an ideal in an extension ring, then on its quotient. -/
@[expose] public section
namespace ANTLocal.Ch13
universe u v
variable {R : Type u} {E : Type v} [CommRing R] [CommRing E] [Algebra R E]

def extensionIdealSubmodule (I : Ideal E) : Submodule R E := I.restrictScalars R

noncomputable def extensionQuotientModule (I : Ideal E) : Module R (E ⧸ I) :=
  inferInstance

theorem extension_quotient_smul (I : Ideal E) (c : R) (a : E) :
    c • Ideal.Quotient.mk I a = Ideal.Quotient.mk I (c • a) := by
  sorry
end ANTLocal.Ch13
