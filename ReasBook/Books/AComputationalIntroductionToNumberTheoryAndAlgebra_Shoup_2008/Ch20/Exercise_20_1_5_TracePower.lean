/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Basic

/-!
# The trace-power sequence `s_j = Tr_{E/F}(ξ ^ j)` of a quotient `E = F[X]/(f)`

Reusable owner for the concrete datum `s_j := Tr_{E / F}(ξ ^ j)` of Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.1 (source Exercise 20.5, printed as Exercise
20.1.5). The extension is the quotient `E = F[X]/(f)`, owned by mathlib as `AdjoinRoot F f`, its
generator `ξ = [X]_f` is `AdjoinRoot.root f`, and the trace `Tr_{E/F}` is the canonical `F`-linear
map `Algebra.trace F (AdjoinRoot f) : AdjoinRoot f →ₗ[F] F`. Only the named datum and its companion
identities live here; the source-facing statements are in `Ch20.Exercise_20_1_5`.

The correctness identity behind the source's second clause is
`Algebra.trace F (AdjoinRoot f) α = ∑ i, a i * tracePower f i` for the coefficients `a` of `α` in
the power basis `1, ξ, …, ξ ^ (ℓ - 1)`: it is pure `F`-linearity of the trace applied to the
basis expansion `α = ∑ i, a i • ξ ^ (i : ℕ)`.
-/

open Polynomial

public section

namespace TracePower

/-- The source datum `s_j := Tr_{E / F}(ξ ^ j) ∈ F` of Exercise 20.1.5: the trace over `F` of the
`j`-th power of the generator `ξ = [X]_f` of the extension `E = F[X]/(f)`. Here `E` is mathlib's
canonical `AdjoinRoot F f` and `ξ` is `AdjoinRoot.root f`. The index is kept in `ℕ` so that `j ≥ ℓ`
stays meaningful; the source only uses `j = 0, …, ℓ - 1`. -/
noncomputable def tracePower {F : Type u} [Field F] (f : F[X]) (j : ℕ) : F :=
  Algebra.trace F (AdjoinRoot f) ((AdjoinRoot.root f) ^ j)

/-- Unfolding companion for `tracePower`: `s_j` is the trace `Tr_{E / F}(ξ ^ j)` of the `j`-th power
of the generator `ξ = [X]_f`. -/
theorem tracePower_def {F : Type u} [Field F] (f : F[X]) (j : ℕ) :
    tracePower f j = Algebra.trace F (AdjoinRoot f) ((AdjoinRoot.root f) ^ j) :=
  sorry

/-- Boundary value `s_0 := Tr_{E / F}(1) = ℓ` of the trace-power sequence: for a monic `f` of degree
`ℓ` the zeroth trace value is the extension degree. This is `Algebra.trace_algebraMap` combined with
`finrank F (AdjoinRoot f) = f.natDegree`, and is the starting value of the source's algorithm for
`s_0, …, s_{ℓ - 1}`. -/
theorem tracePower_zero {F : Type u} [Field F] (f : F[X]) (hf : f.Monic) :
    tracePower f 0 = (f.natDegree : F) :=
  sorry

/-- The power-basis expansion of any `α ∈ E`: `α = ∑ i, a i • ξ ^ (i : ℕ)`, where
`a : Fin ℓ → F` reads off the coefficients of `α` in the `F`-basis `1, ξ, …, ξ ^ (ℓ - 1)` of the
quotient `E = F[X]/(f)`, `ξ = AdjoinRoot.root f`, and `ℓ = f.natDegree`. -/
theorem sum_coeff_root_eq {F : Type u} [Field F] {f : F[X]} (hf : f.Monic) (α : AdjoinRoot f) :
    α = ∑ i : Fin f.natDegree,
      ((AdjoinRoot.powerBasis hf.ne_zero).basis.repr α i) • (AdjoinRoot.root f) ^ (i : ℕ) :=
  sorry

/-- Correctness of the trace evaluation: for an arbitrary `α ∈ E` and any coefficients
`a : Fin ℓ → F` that expand `α = ∑ i, a i • ξ ^ (i : ℕ)` in the generator `ξ = [X]_f`, one has
`Tr_{E / F}(α) = ∑ i, a i * s_i` with `s_i = tracePower f i`. Only the `ℓ` coefficients and the `ℓ`
values `s_i` occur, which is the source's "given `α` along with the `s_i`, compute `Tr_{E / F}(α)`".
The expansion hypothesis is met by the canonical coefficients via `sum_coeff_root_eq`. -/
theorem trace_eq_sum_coeff_tracePower {F : Type u} [Field F] {f : F[X]} (hf : f ≠ 0)
    (a : Fin f.natDegree → F) (α : AdjoinRoot f)
    (hα : α = ∑ i, a i • (AdjoinRoot.root f) ^ (i : ℕ)) :
    Algebra.trace F (AdjoinRoot f) α = ∑ i, a i * tracePower f i :=
  sorry

/-- The `j`-th trace value `s_j := Tr_{E / F}(ξ ^ j)` produced by the algorithm of Exercise 20.1.5 on
input `f`: the entry at index `j < ℓ = f.natDegree` of the output sequence, viewed in the
`j = (i : ℕ)` form used by the power basis `1, ξ, …, ξ ^ (ℓ - 1)`. -/
noncomputable def tracePowerOutput {F : Type u} [Field F] (f : F[X])
    (j : Fin f.natDegree) : F :=
  tracePower f (j : ℕ)

/-- The coefficients the algorithm of Exercise 20.1.5 (2) reads off from `α ∈ E`: the coordinates
`a i` of `α` in the power basis `1, ξ, …, ξ ^ (ℓ - 1)` of `E = F[X]/(f)`, with `ξ = AdjoinRoot.root f`
and `ℓ = f.natDegree`. These are the only data of `α` besides the values `s_i` that the `O(ℓ)`
trace evaluation uses. -/
noncomputable def traceEvalCoeffs {F : Type u} [Field F] (f : F[X]) (hf : f.Monic)
    (α : AdjoinRoot f) : Fin f.natDegree → F :=
  fun i ↦ (AdjoinRoot.powerBasis hf.ne_zero).basis.repr α i

/-- Specification of `traceEvalCoeffs`: the coefficients `traceEvalCoeffs f hf α` are the
coordinates of `α` in the power basis `1, ξ, …, ξ ^ (ℓ - 1)`. -/
theorem traceEvalCoeffs_apply {F : Type u} [Field F] {f : F[X]} (hf : f.Monic)
    (α : AdjoinRoot f) (i : Fin f.natDegree) :
    traceEvalCoeffs f hf α i =
      (AdjoinRoot.powerBasis hf.ne_zero).basis.repr α i :=
  sorry

/-- Membership characterization of the output sequence: `a : Fin ℓ → F` is the algorithm's output
on input `f` exactly when `a j = s_j = Tr_{E / F}(ξ ^ (j : ℕ))` for every `j`, where
`ξ = AdjoinRoot.root f`. -/
theorem eq_tracePowerOutput_iff {F : Type u} [Field F] {f : F[X]} (a : Fin f.natDegree → F) :
    a = tracePowerOutput f ↔
      ∀ j : Fin f.natDegree,
        a j = Algebra.trace F (AdjoinRoot f) ((AdjoinRoot.root f) ^ (j : ℕ)) :=
  sorry

/-- Specification of the algorithm's output as the trace-power sequence: for `j : Fin ℓ` with
`ℓ = f.natDegree`, the output entry `tracePowerOutput f j` is `s_j = Tr_{E / F}(ξ ^ j)`. -/
theorem tracePowerOutput_eq_trace {F : Type u} [Field F] {f : F[X]} (j : Fin f.natDegree) :
    tracePowerOutput f j =
      Algebra.trace F (AdjoinRoot f) ((AdjoinRoot.root f) ^ (j : ℕ)) :=
  sorry

end TracePower

end
