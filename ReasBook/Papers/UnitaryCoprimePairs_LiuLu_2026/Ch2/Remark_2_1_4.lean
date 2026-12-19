/-
Authors: Yankun Wang
-/

module
public import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_5
@[expose] public section

/-! The six source properties. Hard quotient equivalences are statements only:
none is asserted by an axiom or a placeholder proof. Inputs are positive because
the paper fixes positive integers for its unitary functions. -/
namespace UnitaryGCDProperties

def semiAsymmetry : Prop := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.gcdSemi a b ≠ Nat.gcdSemi b a

def semiUnitaryDivisorIff : Prop := ∀ a b d : ℕ, 0 < a → 0 < b → 0 < d →
  (Nat.IsUnitaryDivisor (Nat.gcdSemi a b) d ↔ d ∣ a ∧ Nat.IsUnitaryDivisor b d)

def semiQuotientIff : Prop := ∀ a b d : ℕ, 0 < a → 0 < b → 0 < d →
  (d = Nat.gcdSemi a b ↔ d ∣ a ∧ Nat.IsUnitaryDivisor b d ∧
    Nat.gcdSemi (a / d) (b / d) = 1)

def unitarySymmetry : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Nat.gcdUnitary a b = Nat.gcdUnitary b a

def commonUnitaryDivisorIff : Prop := ∀ a b d : ℕ, 0 < a → 0 < b → 0 < d →
  (Nat.IsUnitaryDivisor (Nat.gcdUnitary a b) d ↔
    Nat.IsUnitaryDivisor a d ∧ Nat.IsUnitaryDivisor b d)

def unitaryQuotientIff : Prop := ∀ a b d : ℕ, 0 < a → 0 < b → 0 < d →
  (d = Nat.gcdUnitary a b ↔ Nat.IsUnitaryDivisor a d ∧ Nat.IsUnitaryDivisor b d ∧
    Nat.gcdUnitary (a / d) (b / d) = 1)

def Statement : Prop := semiAsymmetry ∧ semiUnitaryDivisorIff ∧ semiQuotientIff ∧
  unitarySymmetry ∧ commonUnitaryDivisorIff ∧ unitaryQuotientIff

theorem semiAsymmetry_proof : semiAsymmetry :=
  ⟨10, 12, by decide, by decide, Nat.gcdSemi_ne_symm⟩
theorem unitarySymmetry_proof : unitarySymmetry := fun a b _ _ ↦ Nat.gcdUnitary_comm a b
end UnitaryGCDProperties
