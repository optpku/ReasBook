/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1_Multiplicative

public section

/-!
# The fixed-arity lcm function

For `r : ℕ` the `r`-variable function `(n₁, …, nᵣ) ↦ lcm(n₁, …, nᵣ)` is
`Finset.univ.lcm`.  This module owns that data and its multiplicativity as a
function `Fin r → ℕ → ℂ`.
-/

namespace MultiplicativeTuple

/-- The `r`-variable lcm function `(n₁, …, nᵣ) ↦ lcm(n₁, …, nᵣ) : ℂ`. -/
@[expose] public def tupleLCM (r : ℕ) (n : Fin r → ℕ) : ℂ :=
  ((Finset.univ.lcm n : ℕ) : ℂ)

/-- Evaluation of `tupleLCM`. -/
@[simp] public theorem tupleLCM_apply (r : ℕ) (n : Fin r → ℕ) :
    tupleLCM r n = ((Finset.univ.lcm n : ℕ) : ℂ) := rfl

/- Example 2.1.3. The fixed-arity lcm function `(n₁, …, nᵣ) ↦ lcm(n₁, …, nᵣ)`
is multiplicative. -/
/-- Unproved source claim, retained as a proposition rather than an axiom. -/
@[expose] public def tupleLCMMultiplicativeStatement (r : ℕ) : Prop :=
  1 ≤ r → IsMultiplicative (tupleLCM r)

end MultiplicativeTuple
