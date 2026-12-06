/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_6_14_PolyQuot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Exercise 7.6.14: `ℤ[X] / (X ^ 2 + 1, p) ≅ ℤ_p × ℤ_p` for `p ≡ 1 (mod 4)`

Source: let `p` be a prime with `p ≡ 1 (mod 4)`. Then `ℤ[X] / (X ^ 2 + 1, p)` is isomorphic as a
ring to `ℤ_p × ℤ_p`.

Translation dictionary: `ℤ_p` is `ZMod p`, the ideal `(X ^ 2 + 1, p)` is
`exercise_7_6_14_ideal p`, and the isomorphism is a bundled `RingEquiv`.

For an explicit square root `i` of `-1` in `ZMod p`, the isomorphism is the concrete map sending
the class of `g : ℤ[X]` to the pair `(g(i), g(-i))` of its coefficient reductions modulo `p`,
which is evaluation at `i` and at `-i` (`exercise_7_6_14_ofRoot_apply_mk`). The root `i` exists
because `p % 4 = 1` implies `p % 4 ≠ 3`, equivalently `IsSquare (-1 : ZMod p)`
(`ZMod.exists_sq_eq_neg_one_iff`), and the main theorem is the resulting root-free existence
statement. All maps are constructed; only the bijectivity, root-existence, and root-independence
proof obligations are deferred.
-/

@[expose] public section

open Polynomial

namespace Ch7

/-- The source ideal `(X ^ 2 + 1, p)` of `ℤ[X]`. -/
noncomputable abbrev exercise_7_6_14_ideal (p : ℕ) : Ideal ℤ[X] :=
  Ideal.span ({X ^ 2 + 1, (p : ℤ[X])} : Set ℤ[X])

/-- The source ideal `(X ^ 2 + 1, p)` is the generic ideal `(X ^ 2 + 1, C p)`. -/
theorem exercise_7_6_14_ideal_eq_sqAddOneIdeal (p : ℕ) :
    exercise_7_6_14_ideal p = Ch7.PolyQuot.XsqAddOne.sqAddOneIdeal ℤ (p : ℤ) :=
  sorry

/-- The concrete map `ℤ[X] ⧸ (X ^ 2 + 1, p) →+* ZMod p × ZMod p` sending the class of `g` to the
pair of evaluations `(g(i), g(-i))` of its reduction modulo `p`, for an explicit square root `i`
of `-1` in `ZMod p`. -/
noncomputable def exercise_7_6_14_evalHom (p : ℕ) (hp : p.Prime) (i : ZMod p)
    (hi : i ^ 2 = -1) :
    (ℤ[X] ⧸ exercise_7_6_14_ideal p) →+* (ZMod p × ZMod p) :=
  Ideal.Quotient.lift _
    (RingHom.prod (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) i)
      (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) (-i)))
    (fun _ hg => sorry)

/-- For an explicit square root `i` of `-1` in `ZMod p`, the concrete evaluation map
`exercise_7_6_14_evalHom` is bijective when `p` is prime and `p ≡ 1 (mod 4)`. -/
theorem exercise_7_6_14_evalHom_bijective (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (i : ZMod p) (hi : i ^ 2 = -1) :
    Function.Bijective (exercise_7_6_14_evalHom p hp i hi) :=
  sorry

/-- A concrete ring isomorphism `ℤ[X] ⧸ (X ^ 2 + 1, p) ≃+* ZMod p × ZMod p` associated with an
explicit square root `i` of `-1` in `ZMod p`, namely `g ↦ (g(i), g(-i))`. -/
noncomputable def exercise_7_6_14_ofRoot (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (i : ZMod p) (hi : i ^ 2 = -1) :
    (ℤ[X] ⧸ exercise_7_6_14_ideal p) ≃+* (ZMod p × ZMod p) :=
  RingEquiv.ofBijective (exercise_7_6_14_evalHom p hp i hi)
    (exercise_7_6_14_evalHom_bijective p hp hp4 i hi)

/-- `exercise_7_6_14_ofRoot` agrees with the concrete evaluation map
`exercise_7_6_14_evalHom`. -/
theorem exercise_7_6_14_ofRoot_apply (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (i : ZMod p) (hi : i ^ 2 = -1) (x : ℤ[X] ⧸ exercise_7_6_14_ideal p) :
    exercise_7_6_14_ofRoot p hp hp4 i hi x = exercise_7_6_14_evalHom p hp i hi x :=
  sorry

/-- For a prime `p ≡ 1 (mod 4)`, `-1` is a square in `ZMod p`. -/
theorem exercise_7_6_14_root_exists (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    IsSquare (-1 : ZMod p) :=
  sorry

/-- **Exercise 7.6.14** (`Exercise 7.6.14`). Let `p` be a prime with `p ≡ 1 (mod 4)`. Then
`ℤ[X] / (X ^ 2 + 1, p)` is isomorphic as a ring to `ℤ_p × ℤ_p`, where `ℤ_p` is `ZMod p`. -/
theorem exercise_7_6_14_ringEquiv (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    Nonempty ((ℤ[X] ⧸ exercise_7_6_14_ideal p) ≃+* (ZMod p × ZMod p)) :=
  sorry

/-- On the class of `g`, `exercise_7_6_14_ofRoot` is the pair of evaluations of the reduction of
`g` modulo `p` at the square roots `i` and `-i` of `-1` in `ZMod p`. -/
theorem exercise_7_6_14_ofRoot_apply_mk (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (i : ZMod p) (hi : i ^ 2 = -1) (g : ℤ[X]) :
    exercise_7_6_14_ofRoot p hp hp4 i hi (Ideal.Quotient.mk _ g) =
      (Polynomial.eval i (Polynomial.map (Int.castRingHom (ZMod p)) g),
        Polynomial.eval (-i) (Polynomial.map (Int.castRingHom (ZMod p)) g)) :=
  sorry

end Ch7

-- Canonical mathlib owners and the source-facing declarations of Exercise 7.6.14.
