/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_4

/-! # Example 6 5 8: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

/-- Primitive root is expressed intrinsically as a residue generating all units;
the final printed p in this example refers to the previously fixed modulus n. -/
theorem residue_unit_order (n : ℕ) (hn : 0 < n) (a : (ZMod n)ˣ) :
    a ^ n.totient = 1 ∧ (Subgroup.zpowers a = ⊤ ↔ orderOf a = n.totient) := by sorry

/-- The source uses modulus `n` throughout this example; its final `p` refers to that same modulus. -/
theorem residue_integer_generator_iff_primitive_root (a : ℤ) (n : ℕ) (hn : 0 < n)
    (hcop : IsCoprime a (n : ℤ)) :
    Subgroup.zpowers (Definition_2_7_4.modUnit a hcop) = ⊤ ↔ Definition_2_7_4.modIsPrimitiveRoot a n hn hcop :=
  sorry

end ANT.Ch6

end
