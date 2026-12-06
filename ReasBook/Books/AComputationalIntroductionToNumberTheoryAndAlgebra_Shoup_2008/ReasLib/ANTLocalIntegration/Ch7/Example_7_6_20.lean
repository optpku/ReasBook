/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod

/-! # Example7.6.20 (textbook7.59): Zmod p[i].
The old finiteness helper contains a failed proof. This main file uses the
canonical quotient directly, leaving that shared helper untouched. -/

@[expose] public section

open Polynomial

namespace Ch7.Example_7_6_20

noncomputable def quadraticPolynomial (p : ℕ) : (ZMod p)[X] := X ^ 2 + 1
noncomputable abbrev GaussQuotient (p : ℕ) := AdjoinRoot (quadraticPolynomial p)
noncomputable def i (p : ℕ) : GaussQuotient p := AdjoinRoot.root (quadraticPolynomial p)
noncomputable def ofPair (p : ℕ) (a b : ZMod p) : GaussQuotient p :=
  AdjoinRoot.mk (quadraticPolynomial p) (C a + C b * X)

theorem sourceRepresentation (p : ℕ) (z : GaussQuotient p) :
    ∃! ab : ZMod p × ZMod p, ofPair p ab.1 ab.2 = z := by sorry

theorem card_GaussQuotient (p : ℕ) [NeZero p] : Nat.card (GaussQuotient p) = p ^ 2 := by sorry

theorem i_sq (p : ℕ) : i p ^ 2 = algebraMap (ZMod p) (GaussQuotient p) (-1) := by sorry

theorem add_ofPair (p : ℕ) (a b a' b' : ZMod p) :
    ofPair p a b + ofPair p a' b' = ofPair p (a + a') (b + b') := by sorry

theorem mul_ofPair (p : ℕ) (a b a' b' : ZMod p) :
    ofPair p a b * ofPair p a' b' = ofPair p (a * a' - b * b') (a * b' + a' * b) := by sorry

theorem zero_divisor_two : ofPair 2 1 1 ≠ 0 ∧ (ofPair 2 1 1) ^ 2 = 0 := by sorry

theorem not_isField_two : ¬ IsField (GaussQuotient 2) := by sorry

theorem splitEquiv_modFourEqOne (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (hp1 : p % 4 = 1) :
    ∃ c : ZMod p, c ^ 2 = -1 ∧
      ∃ e : GaussQuotient p ≃+* (ZMod p × ZMod p),
        ∀ a b : ZMod p, e (ofPair p a b) = (a + b * c, a - b * c) := by sorry

theorem not_isField_modFourEqOne (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (hp1 : p % 4 = 1) :
    ¬ IsField (GaussQuotient p) := by sorry

theorem norm_nonzero_modFourEqThree (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by sorry

theorem isField_modFourEqThree (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (hp3 : p % 4 = 3) :
    IsField (GaussQuotient p) := by sorry

/-- The explicit inverse formula, as a multiplication identity in the inherited
quotient ring, avoiding any second global field instance on that ring. -/
theorem inv_ofPair_modFourEqThree (p : ℕ) [Fact p.Prime] (hpodd : Odd p) (hp3 : p % 4 = 3)
    (a b : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    ofPair p a b * ofPair p (a / (a ^ 2 + b ^ 2)) (-(b / (a ^ 2 + b ^ 2))) = 1 := by sorry

end Ch7.Example_7_6_20

end
