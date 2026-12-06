/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_4
public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.Prod

/-!
# Remark 18.4.5: the "just in time" projection loop of Algorithm MP

Source: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4
"Solving sparse linear systems", Remark 18.4.5.

In the main loop of Algorithm MP one computes the projections
`z i := π(α i)` for `i = 0 … 2ℓ − 1` without storing the warehouse `α₀, …, α_{2ℓ−1}`:
one sets `α ← β` and then, for `i ← 0` to `2ℓ − 1`, performs `z i ← π(α)`,
`α ← τ(α)`. The stateful loop is owned here by the linear state step
`projectionStep τ π : V →ₗ[K] (K × V)`, sending `α` to `(π α, τ α)`, and its iteration
`iterProjection`. The concrete output `justInTimeProjections τ β π ell` is the list of
`2ℓ` projections produced by the loop, and the labeled theorem identifies it with the
list accumulated by folding `projectionStep` from the initialization `α ← β`.
-/
public section

open Polynomial List

namespace GeneratingPolynomial

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- The body of the "just in time" projection loop of Algorithm MP: the state `α` is
replaced by `(π α, τ α)`, recording the projection `π α` in the first component and the
updated sequence term `τ α` in the second. -/
def projectionStep (τ : V →ₗ[K] V) (π : V →ₗ[K] K) : V →ₗ[K] ((K × V)) :=
  π.prod τ

/-- The state `[π α, α]` of the projection loop after `n` iterations, starting from the
initialization `α ← β`. The first component is the projection `π(α)`, the second the
current sequence term. -/
def iterProjection (τ : V →ₗ[K] V) (π : V →ₗ[K] K) (n : ℕ) (β : V) : (K × V) :=
  match n with
  | 0 => (π β, β)
  | n + 1 =>
      let next := τ (iterProjection τ π n β).2
      (π next, next)

def projectOrbit (τ : V →ₗ[K] V) (π : V →ₗ[K] K) : ℕ → V → List K
  | 0, _ => []
  | n+1, a => π a :: projectOrbit τ π n (τ a)

/-- The ordered list of projections `z 0, …, z (2ℓ−1)` computed in the main loop of
Algorithm MP: initialize `α ← β`, then for `i = 0 … 2ℓ − 1` record `z i := π(α)` and
update `α ← τ(α)`. -/
def justInTimeProjections (τ : V →ₗ[K] V) (β : V) (π : V →ₗ[K] K) (ell : ℕ) :
    List K :=
  projectOrbit τ π (2 * ell) β

/-- The loop step applied to the state `α` records the projection `π α` and updates the
term to `τ α`: `projectionStep τ π α = (π α, τ α)`. -/
theorem projectionStep_apply (τ : V →ₗ[K] V) (π : V →ₗ[K] K) (α : V) :
    projectionStep τ π α = (π α, τ α) :=
  sorry

/-- The loop state before any iteration is the initialization `α ← β`. -/
theorem iterProjection_zero (τ : V →ₗ[K] V) (π : V →ₗ[K] K) (β : V) :
    iterProjection τ π 0 β = (π β, β) :=
  sorry

/-- One more loop iteration records the projection `π` of the current term and updates it
to its `τ`-image. -/
theorem iterProjection_succ (τ : V →ₗ[K] V) (π : V →ₗ[K] K) (n : ℕ) (β : V) :
    iterProjection τ π (n + 1) β =
      (π (τ (iterProjection τ π n β).2), τ (iterProjection τ π n β).2) :=
  sorry

/-- The projection recorded after `n` loop iterations is `π` of the sequence term `α n`
of (18.5), `(iterProjection τ π n β).1 = π (α τ β n)`. -/
theorem iterProjection_fst (τ : V →ₗ[K] V) (π : V →ₗ[K] K) (n : ℕ) (β : V) :
    (iterProjection τ π n β).1 = π (α τ β n) :=
  sorry

/-- The current term carried by the loop after `n` iterations is the sequence term
`α n = (τ^n) β`, `(iterProjection τ π n β).2 = α τ β n`. -/
theorem iterProjection_snd (τ : V →ₗ[K] V) (π : V →ₗ[K] K) (n : ℕ) (β : V) :
    (iterProjection τ π n β).2 = α τ β n :=
  sorry

/-- Running the main loop of Algorithm MP, i.e. folding the state step `projectionStep τ π`
from the initialization `β` over `i = 0, …, 2ℓ − 1` and accumulating the recorded first
components, yields exactly the just-in-time projection list `justInTimeProjections`. -/
theorem remark_18_4_5_projectionFold_eq (τ : V →ₗ[K] V) (β : V) (π : V →ₗ[K] K)
    (ell : ℕ) :
    ((List.range (2 * ell)).foldl
        (fun (state : (List K) × V) _ ↦
          (state.1 ++ [π state.2], τ state.2)) ([], β)).1 =
      justInTimeProjections τ β π ell :=
  sorry

/-- One further block of `2` iterations extends the projection list by the projections of
the current term and of its `τ`-image. -/
theorem justInTimeProjections_succ (τ : V →ₗ[K] V) (β : V) (π : V →ₗ[K] K) (ell : ℕ) :
    justInTimeProjections τ β π (ell + 1) =
      justInTimeProjections τ β π ell ++ [π (α τ β (2 * ell)), π (α τ β (2 * ell + 1))] :=
  sorry

end GeneratingPolynomial

end
