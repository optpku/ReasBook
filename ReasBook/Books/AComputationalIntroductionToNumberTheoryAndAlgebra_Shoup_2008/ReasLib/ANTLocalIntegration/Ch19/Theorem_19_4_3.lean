/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Norm.Basic

/-! Theorem 19.4.3 (book Theorem 19.17): the norm on nonzero elements
is a surjective multiplicative group homomorphism. -/
@[expose] public section
namespace ANTLocal.Ch19
universe u v
variable (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E]
  [Algebra F E] [FiniteDimensional F E]

noncomputable def unitsNorm : Eˣ →* Fˣ :=
  Units.map (Algebra.norm F : E →* F)

theorem unitsNorm_surjective : Function.Surjective (unitsNorm F E) := by
  exact FiniteField.unitsMap_norm_surjective F E

theorem unitsNorm_value (a : Eˣ) :
    (unitsNorm F E a : F) = Algebra.norm F (a : E) := rfl
end ANTLocal.Ch19
