/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic

/-! Example 13.1.8. The unit group is written additively with Additive, so that its
ZMod (p-1)-module structure has the group operation as vector addition. Scalar
multiplication by an integer residue is the original multiplicative power. -/
@[expose] public section
namespace ANTLocal.Ch13
noncomputable section

def primeUnitsModule (p : ℕ) [Fact p.Prime] :
    Module (ZMod (p - 1)) (Additive (ZMod p)ˣ) :=
  AddCommGroup.zmodModule (n := p - 1) (by
    intro x
    sorry)

local instance primeUnitsModuleInstance (p : ℕ) [Fact p.Prime] :
    Module (ZMod (p - 1)) (Additive (ZMod p)ˣ) := primeUnitsModule p

theorem primeUnits_residue_smul (p : ℕ) [Fact p.Prime] (k : ℤ) (a : (ZMod p)ˣ) :
    (k : ZMod (p - 1)) • Additive.ofMul a = Additive.ofMul (a ^ k) := by
  sorry

theorem primeUnits_residue_independent (p : ℕ) [Fact p.Prime]
    (a : (ZMod p)ˣ) (k l : ℤ) (h : k ≡ l [ZMOD (p - 1 : ℕ)]) :
    a ^ k = a ^ l := by
  sorry
end
end ANTLocal.Ch13
