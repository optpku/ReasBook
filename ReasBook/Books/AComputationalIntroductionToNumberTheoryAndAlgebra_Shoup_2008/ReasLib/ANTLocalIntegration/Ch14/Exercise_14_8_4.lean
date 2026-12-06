/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_4_ModularInverse
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_4_RationalDenominator

/-!
# Exercise 14.8.4: matrices invertible modulo a prime

Let `p` be prime and `A` a square integer matrix. The source defines `A` to be invertible
modulo `p` when an integer matrix `B` exists with `A * B ≡ B * A ≡ I` entrywise modulo `p`, and
asks to show that this is equivalent to `A` being invertible over `ℚ` with every entry of `A⁻¹`
lying in `Q(p)`, the rationals of Example 7.26 whose reduced denominators are coprime to `p`.

The predicate `Ch14.InvertibleMod` and its `ZMod p` characterization live in
`Ch14.Exercise_14_8_4_ModularInverse`; the subring `Q(p) = Ch14.rationalDenominatorSubring p`
and its denominator criterion live in `Ch14.Exercise_14_8_4_RationalDenominator`.
-/

public section

namespace Ch14

/-- Exercise 14.8.4. For a prime `p` and `A ∈ ℤ^{m × m}`, `A` is invertible modulo `p` if and only
if `A` is invertible over `ℚ` (equivalently, the determinant of the rational matrix `A` is
nonzero) and every entry of `A⁻¹` lies in `Q(p)`, i.e. has reduced denominator coprime to `p`. -/
theorem invertibleMod_iff_rational_inverse_mem (p : ℕ) (hp : p.Prime) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) :
    InvertibleMod p A ↔
      IsUnit (A.map (Int.castRingHom ℚ)) ∧
        ∀ i j, ((A.map (Int.castRingHom ℚ))⁻¹) i j ∈ rationalDenominatorSubring p := sorry

/-- Exercise 14.8.4 (1). Forward direction: if `A` is invertible modulo a prime `p`, then `A` is
invertible over `ℚ` and the entries of its rational inverse lie in `Q(p)`. -/
theorem rational_inverse_mem_of_invertibleMod (p : ℕ) (hp : p.Prime) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (hA : InvertibleMod p A) :
    IsUnit (A.map (Int.castRingHom ℚ)) ∧
      ∀ i j, ((A.map (Int.castRingHom ℚ))⁻¹) i j ∈ rationalDenominatorSubring p := sorry

/-- Exercise 14.8.4 (2). Converse direction: if `A` is invertible over `ℚ` and the entries of its
rational inverse lie in `Q(p)`, then clearing the coprime denominators produces an integer matrix
inverse of `A` modulo `p`. -/
theorem invertibleMod_of_rational_inverse_mem (p : ℕ) (hp : p.Prime) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ)
    (hdet : IsUnit (A.map (Int.castRingHom ℚ)))
    (hinv : ∀ i j, ((A.map (Int.castRingHom ℚ))⁻¹) i j ∈ rationalDenominatorSubring p) :
    InvertibleMod p A := sorry


/-- Determinant form of invertibility modulo a prime. -/
theorem invertibleMod_iff_det_coprime (p : ℕ) (hp : p.Prime) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) :
    InvertibleMod p A ↔ Nat.Coprime A.det.natAbs p := by sorry

end Ch14
