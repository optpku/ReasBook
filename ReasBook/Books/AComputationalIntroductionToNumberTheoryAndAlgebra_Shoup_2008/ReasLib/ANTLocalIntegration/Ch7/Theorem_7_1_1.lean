/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Theorem 7.1.1: elementary consequences of the ring axioms

Shoup, §7.1 (source label "Theorem 7.1.1", printed as "Theorem 7.2"): for a ring `R`,
(i) the multiplicative identity `1_R` is unique; (ii) `0_R * a = 0_R` for all `a ∈ R`;
(iii) `(-a) b = -(a b) = a (-b)` for all `a, b ∈ R`; (iv) `(-a) (-b) = a b` for all
`a, b ∈ R`; (v) `(k a) b = k (a b) = a (k b)` for all `k ∈ ℤ` and `a, b ∈ R`.

Throughout Chapter 7 "ring" means commutative ring with unity (Definition 7.1.1, Definition 7.1.2),
so `R` is taken over the typeclass `CommRing R`. Repeated addition `k a` with `k : ℤ` is
represented by integer scalar multiplication `k • a`. All clauses are thin source-faithful bridges
to canonical `CommRing` laws; no new owner is introduced.
-/

public section

universe u

namespace Thm_7_1_1

/-- Theorem 7.1.1 (i): the multiplicative identity of a ring is unique: an element `e` that is a
two-sided identity for multiplication equals `1`. -/
theorem one_eq_of_mul_eq {R : Type u} [CommRing R] {e : R}
    (h_left : ∀ a : R, e * a = a) (h_right : ∀ a : R, a * e = a) : e = 1 := by simpa using h_left 1

/-- Theorem 7.1.1 (ii): `0 * a = 0` in a ring. -/
theorem zero_mul {R : Type u} [CommRing R] (a : R) : (0 : R) * a = 0 := MulZeroClass.zero_mul a

/-- Theorem 7.1.1 (iii): `(-a) * b = -(a * b)` in a ring. -/
theorem neg_mul_eq {R : Type u} [CommRing R] (a b : R) : (-a) * b = -(a * b) := _root_.neg_mul a b

/-- Theorem 7.1.1 (iii): `(-a) * b = a * (-b)` in a ring. -/
theorem neg_mul_eq_mul_neg {R : Type u} [CommRing R] (a b : R) : (-a) * b = a * (-b) := by rw [_root_.neg_mul, _root_.mul_neg]

/-- Theorem 7.1.1 (iv): `(-a) * (-b) = a * b` in a ring. -/
theorem neg_mul_neg {R : Type u} [CommRing R] (a b : R) : (-a) * (-b) = a * b := _root_.neg_mul_neg a b

/-- Theorem 7.1.1 (v): `(k • a) * b = k • (a * b)` for `k : ℤ` in a ring. -/
theorem zsmul_mul_assoc {R : Type u} [CommRing R] (k : ℤ) (a b : R) :
    (k • a) * b = k • (a * b) := by
      refine Int.induction_on k ?_ ?_ ?_
      · simp only [zero_zsmul, MulZeroClass.zero_mul]
      · intro i ih
        simp only [add_zsmul, one_zsmul, add_mul, ih]
      · intro i ih
        simp only [sub_zsmul, one_zsmul, add_mul, neg_mul, ih]

/-- Theorem 7.1.1 (v): `(k • a) * b = a * (k • b)` for `k : ℤ` in a ring. -/
theorem zsmul_mul_eq_mul_zsmul {R : Type u} [CommRing R] (k : ℤ) (a b : R) :
    (k • a) * b = a * (k • b) := by
      calc
        (k • a) * b = k • (a * b) := Thm_7_1_1.zsmul_mul_assoc k a b
        _ = k • (b * a) := by rw [mul_comm a b]
        _ = (k • b) * a := (Thm_7_1_1.zsmul_mul_assoc k b a).symm
        _ = a * (k • b) := mul_comm _ _

/-- Theorem 7.1.1 (v): `a * (k • b) = k • (a * b)` for `k : ℤ` in a ring. -/
theorem mul_zsmul {R : Type u} [CommRing R] (k : ℤ) (a b : R) :
    a * (k • b) = k • (a * b) := by
      rw [mul_comm a (k • b), Thm_7_1_1.zsmul_mul_assoc, mul_comm b a]

end Thm_7_1_1
