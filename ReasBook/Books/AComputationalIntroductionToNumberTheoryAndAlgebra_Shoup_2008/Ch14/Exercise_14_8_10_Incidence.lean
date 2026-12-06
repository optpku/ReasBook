/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily

/-!
# The incidence matrix of a hash family

For a hash family `Φ : R → S → T`, an injection `w : T → ℝ` realizing the target set as non-zero
reals, and enumerations `r : Fin ℓ → R`, `s : Fin n → S` of the key and input sets, the *incidence
matrix* `A` is the `n × ℓ` real matrix with `A i j = w (Φ (r j) (s i))`. This is the "code matrix"
of Shoup Exercise 14.23: its rows the linear-algebra argument of Chapter 14 acts on.

This module owns the construction `HashFamily.incidenceMatrix` together with its entrywise
companion `incidenceMatrix_apply` and the row evaluation `incidenceMatrix_row`, so that later
statements (and other items of §8.7/§14) can import the construction without the source-facing
exercise API.
-/

@[expose] public section

open Matrix

universe u v w

namespace HashFamily

/-- The incidence matrix of a hash family `Φ : R → S → T` realizing the target in `ℝ` via `w`: the
`n × ℓ` matrix `A` with `A i j = w (Φ (r j) (s i))`, where `r : Fin ℓ → R` enumerates the keys and
`s : Fin n → S` enumerates the inputs. -/
def incidenceMatrix {R : Type u} {S : Type v} {T : Type w} (Φ : R → S → T) (w : T → ℝ) {n ℓ : ℕ}
    (r : Fin ℓ → R) (s : Fin n → S) : Matrix (Fin n) (Fin ℓ) ℝ :=
  fun i j ↦ w (Φ (r j) (s i))

/-- Entrywise specification of the incidence matrix: `A i j = w (Φ (r j) (s i))`. -/
theorem incidenceMatrix_apply {R : Type u} {S : Type v} {T : Type w} (Φ : R → S → T) (w : T → ℝ)
    {n ℓ : ℕ} (r : Fin ℓ → R) (s : Fin n → S) (i : Fin n) (j : Fin ℓ) :
    incidenceMatrix Φ w r s i j = w (Φ (r j) (s i)) :=
  rfl

/-- The `i`-th row of the incidence matrix, as a function of the column index:
`(A.row i) j = w (Φ (r j) (s i))`. -/
theorem incidenceMatrix_row {R : Type u} {S : Type v} {T : Type w} (Φ : R → S → T) (w : T → ℝ)
    {n ℓ : ℕ} (r : Fin ℓ → R) (s : Fin n → S) (i : Fin n) :
    (incidenceMatrix Φ w r s).row i = fun j ↦ w (Φ (r j) (s i)) :=
  funext fun _ ↦ rfl

end HashFamily
