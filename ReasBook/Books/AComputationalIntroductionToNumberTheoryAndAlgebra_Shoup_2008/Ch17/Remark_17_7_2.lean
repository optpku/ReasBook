/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_4_1
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Remark 17.7.2 (polynomial interpolation encoding)

Source (Shoup, §17.5.2): if `g ∈ F[X]` has `deg(g) < k` and `x_1, …, x_k` are distinct elements of
`F`, then `g` may be *encoded* as the sequence `(y_1, …, y_k) ∈ F^k` with `y_i = g(x_i)`, and `g`
may be efficiently recovered from this encoding by polynomial interpolation.

Mathlib owns the mathematics: `Lagrange.funEquivDegreeLT` is the linear equivalence from
`Polynomial.degreeLT F k` (polynomials of degree `< k`) to `Fin k → F`, whose forward map sends `g`
to `fun i ↦ g.eval (x i)`, and whose inverse is given by `Lagrange.interpolate`. The declarations
below name the corresponding injectivity, bijectivity, and explicit recovery facts for the source's
`Fin k`-indexed encoding. The source's word "efficiently" is a complexity statement that is not
quantified anywhere in this remark and is not formalized here.
-/

open Polynomial

public section

/-- Remark 17.7.2: the encoding `g ↦ (g(x_i))_{i ∈ Fin k}` of polynomials `g` with `deg(g) < k`
at distinct nodes `x : Fin k → F` is a bijection onto the evaluation sequences `Fin k → F`, so `g`
is recoverable from its encoding (by interpolation). -/
alias recover_polynomial_quadratic_time := ANTLocal.Ch17.interpolation_algorithm

theorem eval_degreeLT_bijective {F : Type u} [Field F] {k : ℕ} (x : Fin k → F)
    (hx : Function.Injective x) :
    Function.Bijective fun y : Polynomial.degreeLT F k ↦ fun i ↦ (y : F[X]).eval (x i) := sorry

/-- Injectivity of the encoding `g ↦ (g(x_i))_{i ∈ Fin k}` at distinct nodes `x : Fin k → F`:
distinct polynomials of degree `< k` have distinct encodings. -/
theorem encode_injective {F : Type u} [Field F] {k : ℕ} (x : Fin k → F)
    (hx : Function.Injective x) :
    Function.Injective fun y : Polynomial.degreeLT F k ↦ fun i ↦ (y : F[X]).eval (x i) :=
  sorry

/-- The Lagrange interpolant of the encoded values `(g(x_i))_{i ∈ Fin k}` at distinct nodes
`x : Fin k → F` recovers the polynomial `g` of degree `< k`; this is a concrete instance of the
source's "algorithm for polynomial interpolation". -/
theorem interpolate_eval_eq_self {F : Type u} [Field F] {k : ℕ} (x : Fin k → F)
    (hx : Function.Injective x) (g : Polynomial.degreeLT F k) :
    (Lagrange.interpolate (Finset.univ : Finset (Fin k)) x
        (fun i ↦ (g : F[X]).eval (x i)) : F[X]) = (g : F[X]) :=
  sorry

end
