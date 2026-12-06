/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Data.ZMod.Basic

/-! Example 19.2.1: the characteristic prime subfield determines the exponent
in the prime-power cardinality of a finite field. -/
@[expose] public section
namespace ANTLocal.Ch19
universe u

theorem finite_field_prime_subfield_dimension (F : Type u) [Field F] [Fintype F] :
    ∃ p : ℕ, p.Prime ∧ ringChar F = p ∧
      ∃ A : Algebra (ZMod p) F,
        letI := A
        Function.Injective (algebraMap (ZMod p) F) ∧
        0 < Module.finrank (ZMod p) F ∧
        Fintype.card F = p ^ Module.finrank (ZMod p) F := by
  sorry
end ANTLocal.Ch19
