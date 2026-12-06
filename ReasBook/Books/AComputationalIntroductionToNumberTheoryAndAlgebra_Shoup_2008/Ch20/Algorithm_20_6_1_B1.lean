/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Finsupp.Fin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_2_RowNullBasis

/-!
# Berlekamp stage 1 (Algorithm B1): repeated squaring, the row table `Q`, and the output basis

Reusable foundation for `Ch20/Algorithm_20_6_1.lean` (source Algorithm 20.6.1, Shoup, *A
Computational Introduction to Number Theory and Algebra*, §20.6, "Stage 1: Construct a basis for
`B`"). On input a monic square-free `f ∈ F[X]` of degree `ℓ > 0`, with `E := F[X]/(f)`,
`ξ := [X]_f ∈ E`, and `S := {ξ^{i-1}}_{i=1}^ℓ`, Algorithm B1 runs

> let `Q` be an `ℓ × ℓ` matrix over `F` (initially with undefined entries)
> compute `α ← ξ^q` using repeated squaring
> `β ← 1_E`
> for `i ← 1` to `ℓ` do // invariant: `β = α^{i-1} = (ξ^{i-1})^q`
>   `Row_i(Q) ← Vec_S(β)`, `Q(i,i) ← Q(i,i) - 1`, `β ← β α`
> compute a basis `{v_i}` of the row null space of `Q` using Gaussian elimination
> for `i = 1,…,r` do `β_i ← Vec_S⁻¹(v_i)`
> output `{β_i}_{i=1}^r`

This module owns the concrete data of the first loop:

* `xiPow q`: the repeated-squaring computation of `α = ξ^q`;
* `b1Row`: the row `Row_i(Q) = Vec_S (β)` with the source's diagonal correction `Q(i,i) - 1`;
* `b1RowTable f q S ℓ i`: the running table `m ↦ Row_{m+1}(Q)`, a map `Fin ℓ → ι → F`;
* `b1Run f α ℓ`: the running values `m ↦ α^m` (`α := ξ^q` for B1), i.e. `β_{m+1} = α^m`;
* `b1TableOf`/`b1RowOf`: the same row and table construction for an arbitrary running value `α^m`,
  so that the Berlekamp row `Vec_S (ρ (S i))` can be read off as a `b1TableOf` row.

Here `Vec_S` is mathlib's `Module.Basis.repr`, the source's `ξ` is `AdjoinRoot.root f`, and `q` is
kept explicit, as in the source (for the chapter's finite fields `q = |F|`). The row null space,
the coordinate transport `β_i := Vec_S⁻¹(v_i)`, and the bundled `RowNullBasis` are owned by
`Ch20.Remark_20_6_2_RowNullBasis` and `Ch20.Algorithm_20_6_1_Transport`.
-/

open Module Polynomial

public section

universe u

namespace Berlekamp

variable {F : Type u} [Field F] {ι : Type} [DecidableEq ι]

/-- Algorithm B1, line `compute α ← ξ^q using repeated squaring`: the source's `α = ξ^q` in
`E = F[X]/(f)`, exponentiated by the binary square-and-multiply routine. -/
noncomputable def xiPow (f : F[X]) (q : ℕ) : AdjoinRoot f :=
  Nat.binaryRec 1 (fun _ b ih ↦ ih * ih * (if b = 1 then AdjoinRoot.root f else 1)) q

/-- Initial value of the repeated-squaring computation: `xiPow f 0 = 1`. -/
theorem xiPow_zero (f : F[X]) : xiPow f 0 = 1 :=
  by simp [xiPow]

/-- The source's row `Row_i(Q) = Vec_S (β)` with the single diagonal correction
`Q(i,i) ← Q(i,i) - 1`: the coordinate row of `β = α^(i-1) = (ξ^(i-1))^q` in the basis `S`
(`Vec_S = S.repr`), decreased by `1` only at its `i`-th entry. The diagonal position `i` is a
parameter, since the row `m` of the running table is evaluated at the source index `i = m + 1`. -/
noncomputable def b1Row (f : F[X]) (q : ℕ) (S : Basis ι F (AdjoinRoot f)) (i : ι) (m : ℕ) :
    ι → F :=
  Function.update (S.repr ((xiPow f q) ^ m)).toFun i
    ((S.repr ((xiPow f q) ^ m)).toFun i - 1)

/-- The running table of Algorithm B1's first loop: `Row_i(Q)` for `i = 1, …, ℓ`. The row indexed
by `m : Fin ℓ` is `Row_{m+1}(Q) = Vec_S (β_{m+1})` with the diagonal correction `Q(i,i) - 1`
applied at the single diagonal position `i`. -/
noncomputable def b1RowTable (f : F[X]) (q : ℕ) (S : Basis ι F (AdjoinRoot f))
    (ℓ : ℕ) (i : ι) : Fin ℓ → ι → F :=
  fun m ↦ b1Row f q S i (m : ℕ)

/-- Algorithm B1's running values: `β` initialised to `1_E = α^0`, multiplied by `α = ξ^q` on
every iteration, i.e. `β_m = α^m` for `m = 0, …, ℓ - 1`. The multiplier `α` is an explicit
argument, so the same loop is read with `α := xiPow f q` for Algorithm B1 and with
`α := b1Rho f q (root f)` for the Berlekamp map `ρ (x) = x^q - x`; this builds the loop invariant
`β = α^(i-1)` into the family. -/
noncomputable def b1Run (f : F[X]) (α : AdjoinRoot f) (ℓ : ℕ) : Fin ℓ → AdjoinRoot f :=
  fun m ↦ α ^ (m : ℕ)

/-- The invariant `β = α^(i-1)` of Algorithm B1's first loop, read on the running values: the
entry for `m` (the loop index `i = m + 1`) is `α^m`. -/
theorem b1Run_getElem (f : F[X]) (α : AdjoinRoot f) (ℓ : ℕ) (m : Fin ℓ) :
    b1Run f α ℓ m = (α ^ (m : ℕ)) :=
  by simp [b1Run]

/-- Algorithm B1 initialises `α ← ξ^q` by repeated squaring, so the running value
`b1Run f (xiPow f q) ℓ m` at index `m` is `α^m = (ξ^q)^m`, the source's `β` at loop index
`i = m + 1`. -/
theorem b1Run_xiPow (f : F[X]) (q : ℕ) (ℓ : ℕ) (m : Fin ℓ) :
    b1Run f (xiPow f q) ℓ m = (xiPow f q ^ (m : ℕ)) :=
  by simp [b1Run]

/-- The table `b1RowTable f q S ℓ i` is the source's `Q` before the Gaussian-elimination step: the
row `m : Fin ℓ` is `Row_{m+1}(Q)`, with the entries `Vec_S (β_{m+1})` of `b1Run`, and the
source's correction `Q(i,i) ← Q(i,i) - 1` applied at the single diagonal position `i`. -/
theorem b1RowTable_apply (f : F[X]) (q : ℕ) (S : Basis ι F (AdjoinRoot f)) (ℓ : ℕ) (i : ι)
    (m : Fin ℓ) (j : ι) :
    b1RowTable f q S ℓ i m j =
      (if j = i then S.repr (b1Run f (xiPow f q) ℓ m) j - 1
        else S.repr (b1Run f (xiPow f q) ℓ m) j) :=
  by
    by_cases h : j = i
    · subst j
      simp [b1RowTable, b1Row, b1Run] <;> rfl
    · simp [b1RowTable, b1Row, b1Run, h] <;> rfl

/-- The diagonal row of Algorithm B1's first loop: the row `m : Fin ℓ` of the table is
`Row_{m+1}(Q)` with the source's correction applied at its own diagonal index `i`, so that
`Q(i,i) ← Q(i,i) - 1` is subtracted at exactly the entry `i` of that row. -/
theorem b1RowTable_self_apply (f : F[X]) (q : ℕ) (S : Basis ι F (AdjoinRoot f)) (ℓ : ℕ) (i : ι)
    (m : Fin ℓ) :
    b1RowTable f q S ℓ i m i = S.repr (b1Run f (xiPow f q) ℓ m) i - 1 :=
  by
    simp [b1RowTable, b1Row, b1Run] <;> rfl

/-- A row of Algorithm B1 built from an arbitrary running value `β`: the coordinate row
`Vec_S (β)` with the source's single diagonal correction `Q(i,i) ← Q(i,i) - 1` at the entry `i`.
For `β = b1Run f (xiPow f q) ℓ m` this is the row `Row_{m+1}(Q)` of the first loop; when `β` is the
Berlekamp row value `b1Run f (b1Rho f q (root f)) ℓ m` it is the diagonal row `b1MatrixRow` of
`Q = Mat_{S,S}(ρ)`. -/
noncomputable def b1RowOf (f : F[X]) {ι : Type} [DecidableEq ι]
    (S : Basis ι F (AdjoinRoot f)) (β : AdjoinRoot f) (i : ι) : ι → F :=
  Function.update (S.repr β : ι →₀ F).toFun i (((S.repr β : ι →₀ F).toFun i) - 1)

/-- The running table `m ↦ Row_{m+1}(Q)` built from the running values `b1Run α ℓ`: its `m`-th row
is the coordinate row `Vec_S (α^m)` with the diagonal correction at `i`. -/
noncomputable def b1TableOf (f : F[X]) {ι : Type} [DecidableEq ι]
    (S : Basis ι F (AdjoinRoot f)) (α : AdjoinRoot f) (ℓ : ℕ) (i : ι) : Fin ℓ → ι → F :=
  fun m ↦ b1RowOf f S (b1Run f α ℓ m) i

/-- Entrywise form of the running table: `b1TableOf f S α ℓ i m j` is `(Vec_S (α^m))_j - 1` when
`j = i` and `(Vec_S (α^m))_j` otherwise. -/
theorem b1TableOf_apply (f : F[X]) {ι : Type} [DecidableEq ι]
    (S : Basis ι F (AdjoinRoot f)) (α : AdjoinRoot f) (ℓ : ℕ) (i j : ι) (m : Fin ℓ) :
    b1TableOf f S α ℓ i m j =
      (if j = i then S.repr (b1Run f α ℓ m) j - 1 else S.repr (b1Run f α ℓ m) j) :=
  by
    by_cases h : j = i
    · subst j
      simp [b1TableOf, b1RowOf, b1Run] <;> rfl
    · simp [b1TableOf, b1RowOf, b1Run, h] <;> rfl

/-- The table of Algorithm B1's first loop as running data: `b1TableOf` evaluated at `α := ξ^q` is
the table `b1RowTable`. -/
theorem b1TableOf_xiPow (f : F[X]) (q : ℕ) {ι : Type} [DecidableEq ι]
    (S : Basis ι F (AdjoinRoot f)) (ℓ : ℕ) (i : ι) :
    b1TableOf f S (xiPow f q) ℓ i = b1RowTable f q S ℓ i :=
  by
    unfold b1TableOf b1RowTable b1RowOf b1Row b1Run
    rfl

end Berlekamp

end
