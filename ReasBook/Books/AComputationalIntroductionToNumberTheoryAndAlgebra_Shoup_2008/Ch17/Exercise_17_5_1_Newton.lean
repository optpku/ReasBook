/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# The incremental Newton interpolation owner (source §17.5, Exercise 17.8)

Shoup §17.5 ("Speeding up algorithms via modular computation") observes that, for the linear
factors `X - x_i` and residues `y_i`, the polynomial Chinese remainder theorem reduces to
interpolation, and asks (Exercise 17.8) to adapt the *incremental* Chinese remaindering algorithms
of Exercises 4.14 and 4.15 to obtain the interpolation algorithm known as **Newton interpolation**.

Writing `nodePoly x n = ∏_{j < n} (X - C (x j))` for the running node polynomial (the polynomial
analogue of the accumulated modulus), the Newton form of the interpolant of the first `n` nodes is

`interpolant x y n = ∑_{i < n} C (dividedDifference x y i) * nodePoly x i`,

where `dividedDifference x y i = y[x_0, …, x_i]` is the backward Newton divided difference. The
incremental step is the single-clause identity `interpolant x y (n + 1) = interpolant x y n +
C (dividedDifference x y n) * nodePoly x n`; iterating it from `interpolant x y 0 = 0` is exactly
the `Nat.rec` fold used for the definition.

This module owns the reusable data (explicit `F[X]`/`F`-valued definitions built from `Finset`
products, polynomial multiplication/subtraction, and field division; none is obtained from a proof
obligation) together with the `Prop`-valued correctness companions, whose proof bodies are deferred
with `:= sorry`. Mathlib's `Lagrange.nodal` and `Lagrange.interpolate` are the canonical owners of
the node polynomial and of the interpolating polynomial and are reused through bridge lemmas.
-/

open Polynomial

@[expose] public section

namespace NewtonInterpolation

universe u

variable {F : Type u} [Field F]

/-- The backward difference operator associated with the node sequence `x`: `backward x n y = y -
x n`. It is the polynomial analogue of the shift used by the incremental Chinese remaindering
correction. -/
def backward (x : ℕ → F) (n : ℕ) (y : F) : F :=
  y - x n

/-- The running node polynomial `nodePoly x n = ∏_{j ∈ range n} (X - C (x j))`, the polynomial
analogue of the accumulated modulus `n₁` in the integer incremental Chinese remaindering
algorithm. Explicit data: a `Finset.range` product of linear factors. -/
noncomputable def nodePoly (x : ℕ → F) (n : ℕ) : F[X] :=
  ∏ j ∈ Finset.range n, (X - C (x j))

/-- The node polynomial is mathlib's canonical `Lagrange.nodal` on the index set `range n`, so
downstream files can use `Lagrange.eval_nodal`, `degree_nodal`, and `nodal_monic` on `nodePoly`. -/
theorem nodePoly_eq_nodal (x : ℕ → F) (n : ℕ) :
    nodePoly x n = Lagrange.nodal (Finset.range n) x :=
  rfl

/-- Backward Newton divided difference `y[x_0, …, x_n]` of the node sequence `x`, as the nested
difference fold `y[x_0, …, x_n] = (y[x_1, …, x_n] - y[x_0, …, x_{n-1}]) / (x n - x 0)` with
`y[x_0] = y 0`. This is the single data owner of the Newton coefficients; the explicit data is a
`Nat.rec` fold over `n` using field division. -/
noncomputable def dividedDifference (x y : ℕ → F) : ℕ → F
  | 0 => y 0
  | m + 1 => (dividedDifference (x ∘ Nat.succ) (y ∘ Nat.succ) m -
      dividedDifference x y m) / (x (m + 1) - x 0)

/-- The Newton interpolant of the first `n` nodes in closed Newton form:
`interpolant x y n = ∑_{i < n} C (dividedDifference x y i) * nodePoly x i`, the closed Newton
form of the polynomial of degree `< n` interpolating `(x_0, y_0), …, (x_{n-1}, y_{n-1})`. Data: a
`Finset` sum of correction terms; the incremental fold is `interpolantAt`. -/
noncomputable def interpolant (x y : ℕ → F) (n : ℕ) : F[X] :=
  ∑ i ∈ Finset.range n, C (dividedDifference x y i) * nodePoly x i

/-! The incremental algorithm's two running data: the running interpolant `interpolantAt` (analogue
of the residue `a`) and the running node product `nodeProductAt` (analogue of the modulus `n₁`). -/

/-- The interpolating polynomial produced by the incremental algorithm after processing the nodes
`x 0, …, x (k - 1)`, obtained recursively from `interpolantAt x y 0 = 0` by adding the correction
term of the new node: `interpolantAt x y (k + 1) = interpolantAt x y k +
C ((y k - (interpolantAt x y k).eval (x k)) * ((nodePoly x k).eval (x k))⁻¹) * nodePoly x k`.
This is the polynomial analogue of Exercise 4.14's incremental step `(a, n) ↦ (a + n h, n · n')`,
processing the pairs one at a time. Explicit data: a `Nat.rec` fold. -/
noncomputable def interpolantAt (x y : ℕ → F) : ℕ → F[X]
  | 0 => 0
  | k + 1 =>
    interpolantAt x y k +
      C ((y k - (interpolantAt x y k).eval (x k)) * ((nodePoly x k).eval (x k))⁻¹) *
        nodePoly x k

/-- The running node product maintained by the incremental algorithm: `nodeProductAt x 0 = 1` and
`nodeProductAt x (k + 1) = nodeProductAt x k * (X - C (x k))`, so `nodeProductAt x n =
nodePoly x n`. This is the polynomial analogue of the accumulated modulus `n₁` processed one factor
at a time. -/
noncomputable def nodeProductAt (x : ℕ → F) : ℕ → F[X]
  | 0 => 1
  | k + 1 => nodeProductAt x k * (X - C (x k))

/-- Base case of the incremental algorithm: `interpolantAt x y 0 = 0`, the empty interpolant. -/
theorem interpolantAt_zero (x y : ℕ → F) : interpolantAt x y 0 = 0 :=
  sorry

/-- One step of the incremental algorithm: `interpolantAt x y (k + 1) = interpolantAt x y k +
C ((y k - (interpolantAt x y k).eval (x k)) * ((nodePoly x k).eval (x k))⁻¹) * nodePoly x k`,
the correction for the new node `x k`. -/
theorem interpolantAt_succ (x y : ℕ → F) (k : ℕ) :
    interpolantAt x y (k + 1) =
      interpolantAt x y k +
        C ((y k - (interpolantAt x y k).eval (x k)) * ((nodePoly x k).eval (x k))⁻¹) *
          nodePoly x k :=
  sorry

/-- The running node product reproduces the node polynomial: `nodeProductAt x n = nodePoly x n`. -/
theorem nodeProductAt_eq_nodePoly (x : ℕ → F) (n : ℕ) :
    nodeProductAt x n = nodePoly x n :=
  sorry

/-- The node polynomial is monic, so `(nodePoly x n).leadingCoeff = 1` and the accumulated modulus
is the analogue of the coprime integer modulus of the incremental Chinese remaindering algorithm. -/
theorem nodePoly_monic (x : ℕ → F) (n : ℕ) : (nodePoly x n).Monic :=
  sorry

/-- The interpolant of the first `l` nodes is what the incremental algorithm computes:
`interpolantAt x y l = interpolant x y l`. In particular `interpolantAt` satisfies the same
one-step recurrence as the Newton coefficients. -/
theorem interpolantAt_eq_interpolant (x y : ℕ → F) (l : ℕ)
    (hnodes : Set.InjOn x (Finset.range l)) :
    interpolantAt x y l = interpolant x y l :=
  sorry

/-- The incremental algorithm's correction term equals the product of the new divided difference
with the accumulated node product: with `dividedDifference x y l` the backward Newton coefficient,
`interpolant x y (l + 1) = interpolant x y l + C (dividedDifference x y l) * nodePoly x l`. -/
theorem interpolantAt_add_correction (x y : ℕ → F) (l : ℕ)
    (hnodes : Set.InjOn x (Finset.range (l+1))) :
    interpolantAt x y (l + 1) =
      interpolant x y l + C (dividedDifference x y l) * nodePoly x l :=
  sorry

/-- The incremental algorithm's output interpolates the data. Under injectivity of the nodes over
`Finset.range n`, `(interpolantAt x y n).eval (x i) = y i` for all `i ∈ Finset.range n`. -/
theorem interpolantAt_eval_node {x y : ℕ → F} {n : ℕ}
    (hnodes : Set.InjOn x (Finset.range n)) :
    ∀ i ∈ Finset.range n, (interpolantAt x y n).eval (x i) = y i :=
  sorry

/-- The incremental algorithm's output has degree `< n`, and equals mathlib's canonical one-shot
interpolant: `interpolantAt x y n = Lagrange.interpolate (Finset.range n) x y`. -/
theorem interpolantAt_eq_lagrange {x y : ℕ → F} {n : ℕ}
    (hnodes : Set.InjOn x (Finset.range n)) :
    interpolantAt x y n = Lagrange.interpolate (Finset.range n) x y :=
  sorry

/-- Base case of the Newton interpolant: `interpolant x y 0 = 0`, the empty interpolant for the
empty node set. -/
theorem interpolant_zero (x y : ℕ → F) : interpolant x y 0 = 0 :=
  sorry

/-- The incremental Newton step: `interpolant x y (n + 1) = interpolant x y n +
C (dividedDifference x y n) * nodePoly x n`. Processing the pair `(x n, y n)` extends the
interpolant of the first `n` nodes by the single correction term whose coefficient is the new
divided difference, the polynomial analogue of the incremental Chinese remaindering step. -/
theorem interpolant_succ (x y : ℕ → F) (n : ℕ) :
    interpolant x y (n + 1) = interpolant x y n + C (dividedDifference x y n) * nodePoly x n :=
  sorry

/-- Base case of the divided difference: `dividedDifference x y 0 = y 0`. -/
theorem dividedDifference_zero (x y : ℕ → F) : dividedDifference x y 0 = y 0 :=
  sorry

/-- The defining backward recurrence of the Newton divided difference:
`dividedDifference x y (m + 1) = (dividedDifference (x ∘ Nat.succ) (y ∘ Nat.succ) m -
dividedDifference x y m) / (x (m + 1) - x 0)`. -/
theorem dividedDifference_succ (x y : ℕ → F) (m : ℕ) :
    dividedDifference x y (m + 1) =
      (dividedDifference (x ∘ Nat.succ) (y ∘ Nat.succ) m - dividedDifference x y m) /
        (x (m + 1) - x 0) :=
  sorry

/-- The explicit closed-form data of the interpolant: `interpolant x y n = ∑_{i ∈ range n}
C (dividedDifference x y i) * nodePoly x i`. -/
theorem interpolant_eq_sum (x y : ℕ → F) (n : ℕ) :
    interpolant x y n = ∑ i ∈ Finset.range n, C (dividedDifference x y i) * nodePoly x i :=
  sorry

/-- The interpolation property of the Newton interpolant: under injectivity of the nodes over
`range n`, `(interpolant x y n).eval (x i) = y i` for every `i ∈ range n`. This is the k-fold
correctness of the incremental algorithm. -/
theorem interpolant_eval_node {x y : ℕ → F} {n : ℕ}
    (hinj : Set.InjOn x (Finset.range n)) :
    ∀ i ∈ Finset.range n, (interpolant x y n).eval (x i) = y i :=
  sorry

/-- The degree bound of the Newton interpolant: under injectivity of the nodes over `range n`,
`(interpolant x y n).degree < n`. This is the source's `deg(g) < k` clause for the interpolant of
`k = n` nodes. -/
theorem interpolant_degree_lt {x y : ℕ → F} {n : ℕ}
    (hinj : Set.InjOn x (Finset.range n)) :
    (interpolant x y n).degree < n :=
  sorry

/-- Bridge to mathlib's canonical Lagrange interpolation: under injectivity of the nodes over
`range n`, `interpolant x y n = Lagrange.interpolate (Finset.range n) x y`, so the incremental
Newton algorithm computes the canonical interpolating polynomial. -/
theorem interpolant_eq_lagrange {x y : ℕ → F} {n : ℕ}
    (hinj : Set.InjOn x (Finset.range n)) :
    interpolant x y n = Lagrange.interpolate (Finset.range n) x y :=
  sorry

/-- Uniqueness of the Newton interpolant: any polynomial `g` with `g.degree < n` and `g.eval (x i) =
y i` for all `i ∈ range n` equals `interpolant x y n`. -/
theorem interpolant_unique {x y : ℕ → F} {n : ℕ} (hinj : Set.InjOn x (Finset.range n))
    {g : F[X]} (hdeg : g.degree < n) (heval : ∀ i ∈ Finset.range n, g.eval (x i) = y i) :
    g = interpolant x y n :=
  sorry

end NewtonInterpolation
