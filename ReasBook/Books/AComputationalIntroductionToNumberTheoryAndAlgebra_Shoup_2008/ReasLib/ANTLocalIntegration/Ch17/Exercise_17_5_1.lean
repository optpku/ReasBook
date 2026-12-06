/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_5_1_Newton
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

/-!
# Exercise 17.5.1 (Newton interpolation)

Source (Shoup §17.5, printed as Exercise 17.8): *"Adapt the algorithms of Exercises 4.14 and 4.15
to obtain an algorithm for polynomial interpolation. This algorithm is called Newton
interpolation."*

The incremental Chinese remaindering of Exercises 4.14/4.15 processes the pairs `(aᵢ, nᵢ)` one at a
time, accumulating the modulus `n = ∏ nᵢ` and the residue `a`. Its polynomial analogue replaces the
coprime moduli `nᵢ` by the pairwise coprime linear polynomials `X - C (xᵢ)` and the residues `aᵢ` by
the values `yᵢ`: the accumulated modulus becomes the node polynomial
`nodePoly x n = ∏_{j < n} (X - C (x j)) = Lagrange.nodal (range n) x`, and the interpolating
polynomial is built one node at a time.

The data owners live in the sibling foundation module `Ch17.Exercise_17_5_1_Newton` (namespace
`NewtonInterpolation`): the node polynomial `NewtonInterpolation.nodePoly`, the backward divided
difference `NewtonInterpolation.dividedDifference`, and the Newton interpolant
`NewtonInterpolation.interpolant x y n = ∑_{i < n} C (dividedDifference x y i) * nodePoly x i`,
a `Nat.rec` fold whose one step is the correction lemma `interpolant_succ`.

This target records the labeled source-facing clauses: (1) the incremental algorithm step, running
residue and running modulus together; (2) its correctness, i.e. the values at the nodes; (3) that
it is the unique interpolating polynomial of degree `< n`, hence mathlib's `Lagrange.interpolate`.

Statements only; every proof body is `:= sorry`.
-/

open Polynomial

@[expose] public section

universe u

namespace NewtonInterpolation

variable {F : Type u} [Field F]

/-- Exercise 17.5.1 (1): the incremental algorithm of Newton interpolation. Starting from the empty
interpolant `interpolantAt x y 0 = 0` and the empty node product `nodeProductAt x 0 = 1`, processing
the node `x k` produces
`interpolantAt x y (k + 1) = interpolantAt x y k +
C ((y k - (interpolantAt x y k).eval (x k)) * ((nodePoly x k).eval (x k))⁻¹) * nodePoly x k`
and multiplies the accumulated node product by `X - C (x k)`. This is the polynomial analogue of
the incremental Chinese remaindering step of Exercise 4.14, processing the pairs one at a time.
`interpolantAt` is the polynomial analogue of the running residue `a` and `nodeProductAt` the
analogue of the accumulated modulus `n₁ n₂`. -/
theorem exercise_17_5_1_algorithm (x y : ℕ → F) (k : ℕ) :
    interpolantAt x y (k + 1) =
        interpolantAt x y k +
          C ((y k - (interpolantAt x y k).eval (x k)) * ((nodePoly x k).eval (x k))⁻¹) *
            nodePoly x k ∧
      nodeProductAt x (k + 1) = nodeProductAt x k * (X - C (x k)) :=
  sorry

/-- Exercise 17.5.1 (2): correctness of the incremental algorithm. Under injectivity of the nodes
over `Finset.range n`, the Newton interpolant of the first `n` nodes takes the prescribed values,
`(interpolant x y n).eval (x i) = y i` for all `i ∈ Finset.range n`. -/
theorem exercise_17_5_1_correct {x y : ℕ → F} {n : ℕ}
    (hnodes : Set.InjOn x (Finset.range n)) :
    ∀ i ∈ Finset.range n, (interpolant x y n).eval (x i) = y i :=
  sorry

/-- Exercise 17.5.1 (3): uniqueness. Under injectivity of the nodes over `Finset.range n`, any
polynomial of degree `< n` that interpolates `(x i, y i)` for `i ∈ Finset.range n` equals the Newton
interpolant `interpolant x y n`; in particular the Newton interpolant is mathlib's canonical
`Lagrange.interpolate (range n) x y`. -/
theorem exercise_17_5_1_unique {x y : ℕ → F} {n : ℕ}
    (hnodes : Set.InjOn x (Finset.range n)) {g : F[X]} (hdeg : g.degree < n)
    (hval : ∀ i ∈ Finset.range n, g.eval (x i) = y i) :
    g = interpolant x y n :=
  sorry


open ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- Incrementally extending the interpolant takes quadratic field operations.
The new correction is divided by the node product evaluated at the new node. -/
theorem newton_interpolation_actual_program :
    ∃ (code : Program) (C : ℕ), 0<C ∧ ∀ (n : ℕ) (x y : Fin n → F),
      Function.Injective x →
      ∃ out : Output F, ∃ p : F[X], polynomialOutput out p ∧
        p.degree < (n : WithBot ℕ) ∧ (∀ i, p.eval (x i) = y i) ∧
        ComputesWithWorkspace code ⟨[n],List.ofFn x ++ List.ofFn y⟩ out
          (C*(n+1)^2) (C*(n+1)) := by sorry

end NewtonInterpolation

end
