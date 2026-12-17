/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_3_UnitaryDivisor
namespace Nat
instance decidableIsUnitaryDivisor (a d : ℕ) : Decidable (IsUnitaryDivisor a d) :=
  inferInstanceAs (Decidable (0 < d ∧ d ∣ a ∧ Nat.Coprime d (a/d)))
end Nat
