/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Even
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers

/-! Shoup, §2.8. A quadratic residue is a square of a unit. -/

@[expose] public section

namespace ZMod

/-- The integer a is a quadratic residue exactly when it is coprime to n
and its residue class is a square. -/
def QuadraticResidue (n : ℕ) (a : ℤ) : Prop :=
  Nat.Coprime a.natAbs n ∧ IsSquare (a : ZMod n)

theorem QuadraticResidue.iff_isSquare {n : ℕ} {a : ℤ} :
    QuadraticResidue n a ↔ Nat.Coprime a.natAbs n ∧ IsSquare (a : ZMod n) :=
  Iff.rfl

theorem QuadraticResidue.iff_exists_sq {n : ℕ} {a : ℤ} :
    QuadraticResidue n a ↔
      Nat.Coprime a.natAbs n ∧ ∃ b : ℤ, (b : ZMod n)^2 = (a : ZMod n) :=
  sorry

theorem QuadraticResidue.iff_mem_mthPowers {n : ℕ} {a : ℤ} :
    QuadraticResidue n a ↔
      ∃ u : (ZMod n)ˣ, (u : ZMod n) = (a : ZMod n) ∧ u ∈ ZMod.Units.mthPowers n 2 :=
  sorry

theorem QuadraticResidue.coprime {n : ℕ} {a : ℤ} (h : QuadraticResidue n a) :
    Nat.Coprime a.natAbs n :=
  h.1

theorem QuadraticResidue.modEq_iff {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD n]) :
    QuadraticResidue n a ↔ QuadraticResidue n b :=
  sorry

/-- A square-root witness is an integer whose square has the required residue. -/
def IsSquareRoot (n : ℕ) (b a : ℤ) : Prop :=
  (b : ZMod n)^2 = (a : ZMod n)

theorem IsSquareRoot.iff {n : ℕ} {b a : ℤ} :
    IsSquareRoot n b a ↔ (b : ZMod n)^2 = (a : ZMod n) :=
  Iff.rfl

theorem QuadraticResidue.iff_exists_isSquareRoot {n : ℕ} {a : ℤ} :
    QuadraticResidue n a ↔ Nat.Coprime a.natAbs n ∧ ∃ b : ℤ, IsSquareRoot n b a :=
  QuadraticResidue.iff_exists_sq

end ZMod
