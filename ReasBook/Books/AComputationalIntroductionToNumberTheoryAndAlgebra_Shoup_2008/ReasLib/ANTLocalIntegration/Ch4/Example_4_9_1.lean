/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Data.List.OfFn

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Example 4.9.1 (source §4.6.3): exact solving of `v A = w` over the integers

Source passage (Shoup, §4.6.3, "Applications to symbolic algebra"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 115.




Later in the same passage Shoup sketches the modular shortcut actually used: instead of Gaussian
elimination over `ℚ` (whose intermediate numerators/denominators can grow), one solves the system
modulo a power `n` of a prime not dividing `det A`, and then recovers the exact rational solution
`v` by rational reconstruction (Theorem 4.6.2 / `RationalReconstruction.reconstruction_ii`); the
running-time analysis of the reconstruction step is deferred to Exercise 14.18 and is **not**
stated here.

## Formalization

The source's objects are a square integer matrix `A`, an integer vector `w`, and the row-vector
system `v A = w` whose unknown `v` lives in `ℚ` (`v ᵥ* A`, mathlib's `Matrix.vecMul`, matches the
source's convention that `v` sits on the left). Since a solution with rational entries is exactly
a solution of the `ℚ`-cast system, the reusable owner is the short predicate
`IntegerSolve.Nonsingular A` (`IsUnit` of the `ℚ`-cast of `A`) together with the exact and modular
solve theorems and the reduction bridge tying them together.

`IntegerSolve.Nonsingular` is *not* `IsUnit A` over `ℤ`: over `ℤ` invertibility forces
`det A = ±1`, which would make `v` integral and contradict the source's remark that `v` generally
has rational entries. The faithful condition is invertibility of the image of `A` under
`Int.castRingHom ℚ`, equivalently `det (A.map (Int.castRingHom ℚ)) ≠ 0`.
-/

open scoped Matrix

public section

namespace IntegerSolve

variable {n : ℕ}

/-- Example 4.9.1 (1): `A` is a *non-singular square integer matrix* — the source's hypothesis on the
input matrix of the system `v A = w`. Formally, the `ℚ`-cast of `A` is a unit of the matrix ring,
i.e. `A.map (Int.castRingHom ℚ)` is invertible over `ℚ`. This is deliberately invertibility over
`ℚ` and not over `ℤ`, because the source's solution `v` generally has rational entries. -/
def Nonsingular (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsUnit (A.map (Int.castRingHom ℚ))

/-- Example 4.9.1 (2): the source's side condition for the modular step — the modulus `N` is one for
which the `ZMod N`-cast of `A` remains invertible. Formally, `A.map (Int.castRingHom (ZMod N))` is
a unit over `ZMod N`. This abstracts the source's "a power `n` of a prime not dividing `det A`"
without committing to an invented size bound; the general `ZMod N` ring keeps the predicate
well-typed for every `N` rather than requiring `N` to be a prime power. -/
def NonsingularMod (A : Matrix (Fin n) (Fin n) ℤ) (N : ℕ) : Prop :=
  IsUnit (A.map (Int.castRingHom (ZMod N)))

/-- Example 4.9.1 (3): the source's explanation that the exact rational solution `v` can be recovered
from the modular solution. `reduceRat N x` is the explicit reduction of a rational number `x` to
`ZMod N`, namely `num / den` reduced modulo `N`. Genuine data: it is a function on `ℚ`, not a
proposition, and depends only on the source's own numerator/denominator presentation of `x`. -/
def reduceRat (N : ℕ) (x : ℚ) : ZMod N :=
  (x.num : ZMod N) * ((x.den : ZMod N))⁻¹

/-- Example 4.9.1 (1): the source's system `v A = w` has a solution `v` with rational entries, and
that solution is unique. Uniqueness is the content of `A` being non-singular: the `ℚ`-linear map
`v ↦ v ᵥ* A.map (Int.castRingHom ℚ)` is injective, so the row-vector equation determines `v`
exactly. The integer vector `w` is read as a rational vector along `Int.castRingHom ℚ`. -/
theorem exists_unique_solution {A : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℤ}
    (hA : Nonsingular A) :
    ∃! v : Fin n → ℚ, v ᵥ* (A.map (Int.castRingHom ℚ)) = fun i ↦ (w i : ℚ) :=
  sorry

/-- Example 4.9.1 (2): the source's modular step. If `N` is a modulus for which the `ZMod N`-cast
of the non-singular integer matrix `A` is invertible — the rôle played in the source by "a power
`n` of a prime not dividing `det A`" — then the system `v A = w` has a solution modulo `N`, and
that solution too is unique. This is the problem that the cheap modular computation actually
solves before the exact `v` is reconstructed. -/
theorem exists_unique_solution_mod {A : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℤ} {N : ℕ}
    (hA : NonsingularMod A N) :
    ∃! v : Fin n → ZMod N,
      v ᵥ* (A.map (Int.castRingHom (ZMod N))) = fun i ↦ (w i : ZMod N) :=
  sorry

/-- Example 4.9.1 (3): reduction coherence for the exact rational solution. The unique solution
`v` of `v A = w` over `ℚ` (clause (1)), reduced componentwise modulo `N`, satisfies the modular
system of clause (2). This is the source's "recover the exact `v`" content: the modular solution
is the reduction of the exact one, so the exact solution can be read off from modular data. -/
theorem solution_reduction {A : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℤ} {N : ℕ}
    (hA : Nonsingular A) (hmod : NonsingularMod A N) (v : Fin n → ℚ)
    (hv : v ᵥ* (A.map (Int.castRingHom ℚ)) = fun i ↦ (w i : ℚ)) :
    (fun i ↦ reduceRat N (v i)) ᵥ* (A.map (Int.castRingHom (ZMod N))) =
      fun i ↦ (w i : ZMod N) :=
  sorry

/-- Bridge companion for `Nonsingular`: non-singularity of the integer matrix `A` is exactly
invertibility of the determinant of its `ℚ`-cast, i.e. `IsUnit (A.map (Int.castRingHom ℚ)).det`.
This exposes the source's "non-singular" in terms of the determinant API so that it can be
supplied or consumed by `Matrix.isUnit_iff_isUnit_det`-style declarations. -/
theorem Nonsingular_iff_isUnit_det (A : Matrix (Fin n) (Fin n) ℤ) :
    Nonsingular A ↔ IsUnit (A.map (Int.castRingHom ℚ)).det :=
  sorry

/-- Bridge companion for `Nonsingular` over the field `ℚ`: the source's "non-singular" reading of
`A` is exactly `det (A.map (Int.castRingHom ℚ)) ≠ 0`, since a rational is a unit precisely when it
is non-zero. This is the form later determinant-based arguments will use. -/
theorem nonsingular_iff_det_ne_zero (A : Matrix (Fin n) (Fin n) ℤ) :
    Nonsingular A ↔ (A.map (Int.castRingHom ℚ)).det ≠ 0 :=
  sorry

/-- Bridge companion for `NonsingularMod`: invertibility of the `ZMod N`-cast of `A` is exactly
invertibility of the determinant of that cast. This is what turns the modular side condition into
a condition on `det (A.map (Int.castRingHom (ZMod N)))`, mirroring the source's formulation of the
modulus condition in terms of `det A`. -/
theorem NonsingularMod_iff_isUnit_det (A : Matrix (Fin n) (Fin n) ℤ) (N : ℕ) :
    NonsingularMod A N ↔ IsUnit (A.map (Int.castRingHom (ZMod N))).det :=
  sorry

/-- Companion definitional lemma for `reduceRat`, exposing the reduction of a rational as
`num / den` modulo `N`. Directed rewriting lemma: it is the normal form of `reduceRat`. -/
theorem reduceRat_def (N : ℕ) (x : ℚ) :
    reduceRat N x = (x.num : ZMod N) * ((x.den : ZMod N))⁻¹ :=
  sorry

/-- Companion for `reduceRat` on integers: an integer `z`, viewed as a rational, reduces to its own
class in `ZMod N`. This is the compatibility of `reduceRat` with the source's integer data `A`, `w`
and lets modular reductions of the system's integer entries be pushed through. -/
theorem reduceRat_int (N : ℕ) (z : ℤ) :
    reduceRat N (z : ℚ) = (z : ZMod N) :=
  sorry


open ANTLocal.IntRAM in
/-- Exact rational row-vector solving by Gaussian elimination has polynomial
running time in the encoded input length. -/
theorem direct_rational_row_solution_polynomial :
    ∃ program : Program, ∃ K C d exponent : ℕ, 0 < K ∧ 0 < C ∧
      ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ),
        Nonsingular A → ∃ v : Fin m → ℚ,
          v ᵥ* (A.map (Int.castRingHom ℚ)) = (fun i ↦ (w i : ℚ)) ∧
          let input := (m : ℤ) :: (List.ofFn fun i ↦ List.ofFn fun j ↦ A i j).flatten ++ List.ofFn w
          ComputesWithin program input
            ((List.ofFn fun i ↦ [(v i).num, ((v i).den : ℤ)]).flatten)
            ((K : ℝ) * ((serialize input).length : ℝ) ^ exponent) C d := by
  sorry

end IntegerSolve

end

/-! Canonical reuse anchors: the mathlib owners the statements above rest on. -/
#check @Matrix.vecMul_surjective_iff_isUnit
#check @Matrix.vecMul_injective_iff_isUnit
#check @Matrix.isUnit_iff_isUnit_det
#check @Int.castRingHom
#check @IntegerSolve.Nonsingular
#check @IntegerSolve.NonsingularMod
#check @IntegerSolve.exists_unique_solution
#check @IntegerSolve.exists_unique_solution_mod
#check @IntegerSolve.solution_reduction
#check @IntegerSolve.reduceRat
