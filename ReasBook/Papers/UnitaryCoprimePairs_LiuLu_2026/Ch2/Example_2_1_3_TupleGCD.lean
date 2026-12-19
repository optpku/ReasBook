/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1_Multiplicative

public section

/-!
# The fixed-arity gcd function

For `r : ℕ` the `r`-variable function `(n₁, …, nᵣ) ↦ gcd(n₁, …, nᵣ)` is
`Finset.univ.gcd`.  This module owns that data and its multiplicativity as a
function `Fin r → ℕ → ℂ`.
-/

namespace MultiplicativeTuple

/-- The `r`-variable gcd function `(n₁, …, nᵣ) ↦ gcd(n₁, …, nᵣ) : ℂ`. -/
@[expose] public def tupleGCD (r : ℕ) (n : Fin r → ℕ) : ℂ :=
  ((Finset.univ.gcd n : ℕ) : ℂ)

/-- Evaluation of `tupleGCD`. -/
@[simp] public theorem tupleGCD_apply (r : ℕ) (n : Fin r → ℕ) :
    tupleGCD r n = ((Finset.univ.gcd n : ℕ) : ℂ) := rfl

/- Example 2.1.3. The fixed-arity gcd function `(n₁, …, nᵣ) ↦ gcd(n₁, …, nᵣ)`
is multiplicative. -/
/-- Unproved source claim, retained as a proposition rather than an axiom. -/
@[expose] public def tupleGCDMultiplicativeStatement (r : ℕ) : Prop :=
  1 ≤ r → IsMultiplicative (tupleGCD r)

end MultiplicativeTuple
