/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Matrices invertible modulo a prime (Exercise 14.8.4)

This module owns the source's concrete notion of a square integer matrix being invertible modulo
`p`, its entrywise congruence presentation, and its characterization through the reduction map to
`ZMod p`. The rational-denominator counterpart lives in
`Ch14.Exercise_14_8_4_RationalDenominator`.
-/

public section

namespace Ch14

/-- Exercise 14.8.4. For a natural number `p` and a square integer matrix `A`, `A` is invertible
modulo `p` if there is an integer matrix `B` with `A * B ≡ 1` and `B * A ≡ 1` entrywise modulo
`p`; equivalently, both `1 - A * B` and `1 - B * A` have all entries divisible by `p`. -/
def InvertibleMod (p : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ B : Matrix (Fin m) (Fin m) ℤ,
    (∀ i j, (p : ℤ) ∣ (1 - A * B) i j) ∧ (∀ i j, (p : ℤ) ∣ (1 - B * A) i j)

/-- Exercise 14.8.4 (1). The defining condition of `InvertibleMod p A` is the source's
corresponding-entry congruence `A * B ≡ 1` and `B * A ≡ 1` modulo `p`. -/
theorem invertibleMod_iff_exists_modEq (p : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    InvertibleMod p A ↔
      ∃ B : Matrix (Fin m) (Fin m) ℤ,
        (∀ i j, (A * B) i j ≡ 1 [ZMOD (p : ℤ)]) ∧
          (∀ i j, (B * A) i j ≡ 1 [ZMOD (p : ℤ)]) := sorry

/-- Exercise 14.8.4 (2). For `p ≠ 0`, an integer matrix is invertible modulo `p` exactly when its
reduction modulo `p` is a unit of the ring of `p × p` matrices over `ZMod p`. -/
theorem invertibleMod_iff_isUnit_map [NeZero p] {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    InvertibleMod p A ↔ IsUnit (A.map (Int.castRingHom (ZMod p))) := sorry

/-- Exercise 14.8.4 (3). Equivalently, the reduction modulo `p` of `A` has a unit determinant in
`ZMod p`. -/
theorem invertibleMod_iff_det_map_isUnit [NeZero p] {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    InvertibleMod p A ↔ IsUnit (A.map (Int.castRingHom (ZMod p))).det := sorry

/-- Exercise 14.8.4 (4). The identity matrix is invertible modulo `p` with inverse itself. -/
theorem invertibleMod_one (p : ℕ) {m : ℕ} : InvertibleMod p (1 : Matrix (Fin m) (Fin m) ℤ) :=
  sorry

/-- Exercise 14.8.4 (5). Invertibility modulo `p` is preserved by matrix multiplication. -/
theorem invertibleMod_mul (p : ℕ) {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ}
    (hA : InvertibleMod p A) (hB : InvertibleMod p B) : InvertibleMod p (A * B) := sorry

end Ch14
