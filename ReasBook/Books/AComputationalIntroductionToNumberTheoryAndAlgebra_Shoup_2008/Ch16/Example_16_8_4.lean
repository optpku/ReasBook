/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
namespace ANTLocal.Ch16.FourBit
open Polynomial
noncomputable def modulus : (ZMod 2)[X] := X ^ 4 + X ^ 3 + 1
theorem modulus_irreducible : Irreducible modulus := by sorry
instance : Fact (Irreducible modulus) := ⟨modulus_irreducible⟩
abbrev F16 := AdjoinRoot modulus
noncomputable def xi : F16 := AdjoinRoot.root modulus
theorem xi_relation : xi ^ 4 + xi ^ 3 + 1 = 0 := by sorry
theorem cardinality : Nat.card F16 = 16 := by sorry

open scoped BigOperators

/-- The high bit is the coefficient of X³, as in Example 16.16. -/
noncomputable def bitsToPoly (a : BitVec 4) : (ZMod 2)[X] :=
  ∑ i : Fin 4, if a.getLsbD i.val then X ^ i.val else 0

def polynomialToBits (p : (ZMod 2)[X]) : BitVec 4 :=
  BitVec.ofNat 4 (∑ i : Fin 4, if p.coeff i.val = 1 then 2 ^ i.val else 0)

noncomputable def fromBits (a : BitVec 4) : F16 :=
  AdjoinRoot.mk modulus (bitsToPoly a)

noncomputable def multiplyBits (a b : BitVec 4) : BitVec 4 :=
  polynomialToBits ((bitsToPoly a * bitsToPoly b) %ₘ modulus)

theorem fromBits_bijective : Function.Bijective fromBits := sorry

theorem addBits_correct (a b : BitVec 4) :
    fromBits (a ^^^ b) = fromBits a + fromBits b := sorry

theorem multiplyBits_correct (a b : BitVec 4) :
    fromBits (multiplyBits a b) = fromBits a * fromBits b := sorry

theorem example_1001_mul_0011 :
    multiplyBits (BitVec.ofNat 4 9) (BitVec.ofNat 4 3) = BitVec.ofNat 4 2 := sorry

theorem modulus_evaluations_and_quadratic :
    modulus.eval 0 = 1 ∧ modulus.eval 1 = 1 ∧
      (∀ p : (ZMod 2)[X], p.natDegree = 2 →
        (Irreducible p ↔ p = X ^ 2 + X + 1)) ∧
      (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 4 + X ^ 2 + 1 ∧
      modulus ≠ (X ^ 2 + X + 1) ^ 2 := sorry

/-- The entries of the printed table of ξ¹ through ξ¹⁵ (PDF p. 456). -/
def powerTable : List (BitVec 4) :=
  [2, 4, 8, 9, 11, 15, 7, 14, 5, 10, 13, 3, 6, 12, 1].map (BitVec.ofNat 4)

theorem powerTable_correct :
    (∀ i : Fin 15, fromBits powerTable[i.val]! = xi ^ (i.val + 1)) ∧
      (∀ a : BitVec 4, a ∈ powerTable ↔ a ≠ 0) ∧
      powerTable.Nodup := sorry

end ANTLocal.Ch16.FourBit
