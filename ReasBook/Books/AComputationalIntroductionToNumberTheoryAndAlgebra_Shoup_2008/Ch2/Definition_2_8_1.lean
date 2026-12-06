/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1

/-! Shoup, §2.8. The same definition is expressed as a congruence with a
coprimality condition, or as membership in the squares of the unit group. -/

public section

namespace ZMod

theorem quadraticResidue_iff_isSquare {n : ℕ} {a : ℤ} :
    QuadraticResidue n a ↔ Nat.Coprime a.natAbs n ∧ IsSquare (a : ZMod n) :=
  QuadraticResidue.iff_isSquare

theorem isSquareRoot_iff {n : ℕ} {b a : ℤ} :
    IsSquareRoot n b a ↔ (b : ZMod n)^2 = (a : ZMod n) :=
  IsSquareRoot.iff

theorem quadraticResidue_iff_mem_mthPowers {n : ℕ} {a : ℤ} :
    QuadraticResidue n a ↔
      ∃ u : (ZMod n)ˣ, (u : ZMod n) = (a : ZMod n) ∧ u ∈ ZMod.Units.mthPowers n 2 :=
  QuadraticResidue.iff_mem_mthPowers

end ZMod
