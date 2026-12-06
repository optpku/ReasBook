/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_4_ModularInverse

/-!
# Rationals with denominators coprime to `p` (Exercise 14.8.4)

Example 7.26 defines `Q(m)` as the rationals whose reduced denominator is coprime to `m`. This
module owns that concrete subring of `ℚ`, the reduced-representation description `q = a / b` with
`Nat.Coprime b p`, and the criterion for the entries of the rational inverse of an integer matrix
to lie in `Q(p)`.
-/

public section

namespace Ch14

/-- Example 7.26, as used in Exercise 14.8.4. `Q(p)` is the subring of `ℚ` consisting of the
rationals whose reduced denominator is coprime to `p`. -/
def rationalDenominatorSubring (p : ℕ) : Subring ℚ where
  carrier := {q : ℚ | Nat.Coprime q.den p}
  zero_mem' := Nat.coprime_one_left p
  one_mem' := by simp
  add_mem' := by sorry
  neg_mem' := by sorry
  mul_mem' := by sorry

/-- Exercise 14.8.4 (1). A rational number lies in the concrete `Q(p)` of Example 7.26 exactly
when its reduced denominator is coprime to `p`. -/
theorem mem_rationalDenominatorSubring_iff (p : ℕ) (q : ℚ) :
    q ∈ rationalDenominatorSubring p ↔ Nat.Coprime q.den p :=
  Iff.rfl

/-- Exercise 14.8.4 (2). `Q(p)` consists exactly of the rationals admitting a representation
`a / b` with `a ∈ ℤ` and `b` coprime to `p`, which is the textbook description of `Q(p)`. -/
theorem mem_rationalDenominatorSubring_iff_exists (p : ℕ) (q : ℚ) :
    q ∈ rationalDenominatorSubring p ↔
      ∃ a : ℤ, ∃ b : ℕ, Nat.Coprime b p ∧ b ≠ 0 ∧ q = (a : ℚ) / (b : ℚ) := sorry

/-- Exercise 14.8.4 (3). Every entry of the rational inverse of an integer matrix lies in `Q(p)`
if and only if its reduced denominator is coprime to `p`. -/
theorem rationalInverse_mem_iff_den_coprime (p : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    (∀ i j, ((A.map (Int.castRingHom ℚ))⁻¹) i j ∈ rationalDenominatorSubring p) ↔
      ∀ i j, Nat.Coprime (((A.map (Int.castRingHom ℚ))⁻¹) i j).den p := sorry

/-- Exercise 14.8.4 (4). The rational inverse of an integer matrix has all entries in `Q(p)`
when its determinant is coprime to p: each cofactor is an integer, and the inverse is the
adjugate divided by the determinant. -/
theorem rationalInverse_mem_of_det_mem (p : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (h : Nat.Coprime A.det.natAbs p) (hdet : A.det ≠ 0) :
    ∀ i j, ((A.map (Int.castRingHom ℚ))⁻¹) i j ∈ rationalDenominatorSubring p := sorry

end Ch14
