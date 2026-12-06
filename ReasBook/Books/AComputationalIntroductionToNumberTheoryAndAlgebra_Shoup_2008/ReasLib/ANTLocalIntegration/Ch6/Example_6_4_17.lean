/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_4_5
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! # Example 6 4 17: source-faithful local Statement stage. -/

@[expose] public section

namespace ANT.Ch6

/-- The complete square-class interpretation of textbook Example6.51. -/
theorem odd_prime_square_class_group (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    (a : (ZMod p)ˣ) (ha : a ∉ (unitSquareHom p).range) :
    Nat.card (unitSquareHom p).range = (p - 1) / 2 ∧
    ((unitSquareHom p).ker : Set (ZMod p)ˣ) = {1, -1} ∧
    Nat.card ((ZMod p)ˣ ⧸ (unitSquareHom p).range) = 2 ∧
    (∀ z : ℤ, a ^ z ∈ (unitSquareHom p).range ↔ Even z) ∧
    (∃ e : Multiplicative (ZMod 2) ≃* ((ZMod p)ˣ ⧸ (unitSquareHom p).range),
      e (Multiplicative.ofAdd (0 : ZMod 2)) = 1 ∧
      e (Multiplicative.ofAdd (1 : ZMod 2)) = QuotientGroup.mk a) ∧
    (∀ b c : (ZMod p)ˣ, b ∉ (unitSquareHom p).range → c ∉ (unitSquareHom p).range →
      b * c ∈ (unitSquareHom p).range) := by sorry

/-- Equal squares in odd-prime units determine elements up to sign. -/
theorem odd_prime_units_square_eq_iff (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    (b c : (ZMod p)ˣ) : b ^ 2 = c ^ 2 ↔ b = c ∨ b = -c :=
  sorry

/-- The squaring map induces the first-isomorphism-theorem map onto its actual image. -/
noncomputable def odd_prime_square_image_equiv (p : ℕ) [Fact p.Prime] :
    ((ZMod p)ˣ ⧸ (unitSquareHom p).ker) ≃* (unitSquareHom p).range :=
  QuotientGroup.quotientKerEquivRange (unitSquareHom p)

/-- `τ(z)` is the class of `a^z` in the quotient by the image of squaring. -/
def squareClassPower (p : ℕ) (a : (ZMod p)ˣ) :
    Multiplicative ℤ →* ((ZMod p)ˣ ⧸ (unitSquareHom p).range) :=
  (QuotientGroup.mk' (unitSquareHom p).range).comp (zpowersHom (ZMod p)ˣ a)

theorem squareClassPower_ker_surjective (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    (a : (ZMod p)ˣ) (ha : a ∉ (unitSquareHom p).range) :
    Subgroup.toAddSubgroup' (squareClassPower p a).ker = AddSubgroup.zmultiples (2 : ℤ) ∧
      Function.Surjective (squareClassPower p a) :=
  sorry

theorem squareClassPower_mod_two (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    (a : (ZMod p)ˣ) (ha : a ∉ (unitSquareHom p).range) :
    ∃ e : Multiplicative (ZMod 2) ≃* ((ZMod p)ˣ ⧸ (unitSquareHom p).range),
      ∀ z : ℤ, e (Multiplicative.ofAdd (z : ZMod 2)) =
        squareClassPower p a (Multiplicative.ofAdd z) :=
  sorry

end ANT.Ch6

end
