/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Remark 18.4.4: the "just in time" strategies for Algorithm MP

Source: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4
"Solving sparse linear systems", Remark 18.4.4.

In the sparse-linear-system application of Algorithm MP the sequence `Ψ` of (18.5) is
`α i = τ^i β`, and one must not store the warehouse `α₀, …, α_{2ℓ−1}`. Instead two
"just in time" recomputations are used inside the main loop of Algorithm MP, each of
which agrees with the corresponding static (warehouse) formula:

* the projections `z i := π(α i)` for `i = 0 … 2ℓ−1`, computed by the loop
  `α ← β`; then for `i ← 0` to `2ℓ−1` do `z i ← π(α)`, `α ← τ(α)`;
* the pairing `ν := g ⋆ Ψ ∈ V` for `g = ∑_{j≤k} a_j X^j`, computed by the Horner-like
  scheme `ν ← 0`; then for `j ← k` down to `0` do `ν ← τ(ν) + a_j • β`.

The mathematical content formalized here is that these two iterative procedures compute
exactly the direct formulas `π((τ^i) β)` and `∑_j a_j • (τ^j β)` (equivalently
`(aeval τ g) • β`), i.e. that the constant-space loops agree with the warehouse
formulas. The companion `O(ℓ²)`/`O(ℓ)`/`O(ℓ)` resource claim is the §18.4 complexity
discussion and is already carried by `Ch18.AlgorithmMPCost`, so it is not re-owned here.

The static pairing identity itself is mathlib's `Polynomial.aeval_eq_sum_range`, and the
`α ← τ(α)` update is the iterate `(τ ^ i) β`; no new mathematical object is introduced.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- The sequence term `α i` of the source's sequence `Ψ` of (18.5): with `τ` the generating
endomorphism and `β` the initial vector, `α i := (τ^i) β`. This is the object that the
"just in time" projection loop recomputes as `α ← β`, `α ← τ(α)`, and the warehouse stores
as `α₀, …, α_{2ℓ−1}`. -/
@[expose] def α (τ : V →ₗ[K] V) (β : V) (i : ℕ) : V := (τ ^ i) β

/-- The value of the iterate sequence at index `i`. -/
theorem α_apply (τ : V →ₗ[K] V) (β : V) (i : ℕ) : α τ β i = (τ ^ i) β := rfl

/-- Remark 18.4.4 (1): the Horner-like "just in time" scheme for the pairing `g ⋆ Ψ`.
For `g = ∑_{j≤k} a_j X^j`, running `ν ← 0`; then `ν ← τ(ν) + a_j • β` for `j = k` down
to `0` yields the same vector as the direct warehouse sum `∑_j a_j • (τ^j β)`, i.e. the
action of the generating polynomial `g` on `β`, `(aeval τ g) • β`.

The source's index range `j = 0 … k` is the range `Finset.range (g.natDegree + 1)`. -/
theorem remark_18_4_4_pairing_eq_sum (τ : V →ₗ[K] V) (β : V) (g : K[X]) :
    (Polynomial.aeval τ g) • β
      = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i • (τ ^ i) β :=
  sorry

/-- Remark 18.4.4 (1): the recursive value accumulated by the source's Horner-like scheme
`ν ← 0`; then `ν ← τ(ν) + a_j • β` for `j = k` down to `0`. Folding the coefficient list of
`g` from high degree down to `0` via `fun j acc ↦ τ acc + g.coeff j • β` produces this `ν`.
The theorem `remark_18_4_4_horner_eq_aeval` below identifies it with the canonical
`Polynomial.aeval` evaluation of the generating polynomial at `τ`. -/
def hornerScheme (τ : V →ₗ[K] V) (β : V) (g : K[X]) : V :=
  (List.range (g.natDegree + 1)).foldr (fun j acc ↦ τ acc + g.coeff j • β) 0

/-- Remark 18.4.4 (1): the Horner-like "just in time" loop value `ν` equals the canonical
`Polynomial.aeval` evaluation `(aeval τ g) • β`. This transports between the recursive loop
value `hornerScheme τ β g` and mathlib's polynomial-arithmetic form of the pairing `g ⋆ Ψ`,
complementing the static sum identity. -/
theorem remark_18_4_4_horner_eq_aeval (τ : V →ₗ[K] V) (β : V) (g : K[X]) :
    hornerScheme τ β g = (Polynomial.aeval τ g) • β :=
  sorry

/-- Remark 18.4.4 (2): the loop invariant of the "just in time" strategy for the projections.
Starting from `α ← β`, the update `α ← τ(α)` applied `i` times yields the direct (warehouse)
sequence term `α i := (τ^i) β` of `Ψ` in (18.5); here `Nat.iterate τ i β` is that iterated
update and `α τ β i = (τ^i) β`. The source's index range `i = 0 … 2ℓ−1` is unnecessary for the
invariant, which is stated at a general index `i : ℕ`. -/
theorem remark_18_4_4_projection_loop_eq (τ : V →ₗ[K] V) (β : V) (i : ℕ) :
    Nat.iterate (fun v ↦ τ v) i β = α τ β i :=
  sorry

/-- Remark 18.4.4 (2): the projected value `z i := π(α)` produced by the "just in time"
projection loop equals the direct warehouse projection `π(α i) = π((τ^i) β)`, i.e. the
sequence term of `Ψ` in (18.5) under `π`. The source's range `i = 0 … 2ℓ−1` is not needed
for the identity; the bound remains visible in the source passage. -/
theorem remark_18_4_4_projection_eq_apply (τ : V →ₗ[K] V) (β : V) (π : V →ₗ[K] K) (i : ℕ) :
    π (α τ β i) = π ((τ ^ i) β) :=
  rfl

/-- Remark 18.4.4 (2): companion recording the `α ← τ(α)` update of the just-in-time
projection loop, `(τ^(i+1)) β = τ ((τ^i) β)`, the successor step whose unwinding gives
`remark_18_4_4_projection_loop_eq`. -/
theorem remark_18_4_4_projection_shift (τ : V →ₗ[K] V) (β : V) (i : ℕ) :
    (τ ^ (i + 1)) β = τ ((τ ^ i) β) := by
  rw [pow_succ', Module.End.mul_apply]

end GeneratingPolynomial

end

/- Remark 18.4.4 (canonical reuse): the static pairing identity underlying both the
warehouse formula and the Horner-like scheme is mathlib's `Polynomial.aeval_eq_sum_range`.
The "just in time" pairing loop computes the value checked below. -/
#check Polynomial.aeval_eq_sum_range
