/-
Authors: Yankun Wang
-/

module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Size

/-! Exercise 14.8.6: determinant/Cramer bounds supply a small usable prime and
polynomial bit-length bounds for the reduced rational solution. B bounds both
the matrix and the right-hand side. -/
@[expose] public section
namespace ANTLocal.Ch14
open scoped BigOperators Matrix

theorem small_prime_not_dividing_det {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : A.det ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p ≤ A.det.natAbs + 1 ∧ ¬ (p : ℤ) ∣ A.det := by
  sorry

theorem determinant_height_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : ℕ) (hB : 1 ≤ B) (hentries : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ m.factorial * B ^ m := by
  sorry

theorem rational_solution_height_bound {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ) (v : Fin m → ℚ)
    (hA : A.det ≠ 0) (B : ℕ) (hB : 1 ≤ B)
    (hentries : ∀ i j, (A i j).natAbs ≤ B) (hw : ∀ i, (w i).natAbs ≤ B)
    (hv : v ᵥ* A.map (Int.castRingHom ℚ) = fun j => (w j : ℚ)) :
    ∀ j, (v j).num.natAbs ≤ m.factorial * B ^ m ∧
      (v j).den ≤ m.factorial * B ^ m := by
  sorry

theorem rational_solution_bitlength_bound {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ) (v : Fin m → ℚ)
    (hA : A.det ≠ 0) (B : ℕ) (hB : 1 ≤ B)
    (hentries : ∀ i j, (A i j).natAbs ≤ B) (hw : ∀ i, (w i).natAbs ≤ B)
    (hv : v ᵥ* A.map (Int.castRingHom ℚ) = fun j => (w j : ℚ)) :
    ∀ j, (v j).num.natAbs.size ≤ (m + 1) * (m.size + B.size + 2) ∧
      (v j).den.size ≤ (m + 1) * (m.size + B.size + 2) := by
  sorry

theorem usable_prime_bitlength_bound {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.det ≠ 0)
    (B : ℕ) (hB : 1 ≤ B) (hentries : ∀ i j, (A i j).natAbs ≤ B) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ A.det ∧
      p.size ≤ (m + 1) * (m.size + B.size + 3) := by
  sorry
end ANTLocal.Ch14
