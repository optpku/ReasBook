/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_7_2_ErrorTerm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Mul

/-!
# The extended Euclidean algorithm transition matrix `Mᵢ`

Source (Shoup, §4.2 "The extended Euclidean algorithm"). For the EEA table
`EEA(n, b) = {(r i, s i, t i)}` with quotient column `q i`, the source forms the `2 × 2`
transition matrix

`!![0, 1; 1, -q i]`

and lets `Mᵢ` be the product of the first `i` such matrices, i.e.
`Mᵢ = !![0, 1; 1, -qᵢ] * ⋯ * !![0, 1; 1, -q₁]`, with `M₀` the `2 × 2` identity matrix. The
defining read-off of this item is then `Mᵢ = !![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]` for `i = 0, …, λ`.

The reusable datum is the quotient column `q`, which the project's `ReconstructionState`
(`Ch4.Exercise_4_7_2_ErrorTerm`) does not store but which is *read off* the table as the
Euclidean quotient of consecutive remainders. `EeaMatrix S` packages `q`, the derived matrix
family `M`, the one-step transition matrix, and the recursion; its non-`Prop` fields are
concrete data and only the `Prop`-valued laws `q_eq`, `M_zero`, and `step` are deferred. The
source read-off is a separate complete predicate `EeaMatrix.IsCoefficientFamily`, not a field, so
no owner API assumes the conclusion it is meant to state.

Only the statement skeleton is given here; every `Prop`-valued law has proof body `:= sorry`.
-/

public section

namespace RationalReconstruction

variable {n b : ℕ}

/-- The source's Euclidean quotient `q i = ⌊r i / r (i+1)⌋` of consecutive remainders of the EEA
table on `(n, b)`: an integer division, packaged separately from the table so that a matrix owner
can carry the quotient column explicitly. `Int.ediv` is the truncated (towards zero) integer
division, matching the source's `⌊r / r'⌋` for the nonnegative EEA remainders. -/
def eeaQuotient (x y : ℤ) : ℤ :=
  x / y

/-- Spec of `eeaQuotient`: the Euclidean division identity `q * y + x % y = x`, i.e. `x` decomposes
as the multiple `q * y` plus the remainder `x % y`. This is the defining property of the source's
quotient `q i = ⌊r i / r (i+1)⌋` and the only fact later statements should need about it. -/
theorem eeaQuotient_spec (x y : ℤ) : eeaQuotient x y * y + x % y = x :=
  sorry

/-- The source's one-step transition matrix `!![0, 1; 1, -q' ]`, the concrete data the recursive
product of the source's `Mᵢ` is built from. Parameterized by the quotient `q'`. -/
def EeaMatrix.transMat (q' : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, -q']

/-- `EeaMatrix S` is the source's matrix family `Mᵢ` of the extended Euclidean algorithm on the
table `S = EEA(n, b)`, together with the quotient column it is built from.

The concrete data are the quotient column `q`, the one-step transition matrix `trans`, and the
matrix family `M`. The `Prop`-valued fields `q_eq`, `M_zero` and `step` record the source's
constructions: `q` is the Euclidean quotient column, `M₀` is the `2 × 2` identity, and `M`
satisfies the recursive step `M (i+1) = trans (q (i+1)) * M i`. Only these laws are proof
debt; the read-off `M i = !![s i, t i; s (i+1), t (i+1)]` is stated by
`EeaMatrix.IsCoefficientFamily` instead of being assumed. -/
structure EeaMatrix {n b : ℕ} (S : ReconstructionState n b) where
  /-- The source's quotient column `q i = ⌊r i / r (i+1)⌋` read off the EEA table. -/
  q : ℕ → ℤ
  /-- The quotient column is the Euclidean quotient of consecutive remainders of `S`. -/
  q_eq : ∀ i, q i = eeaQuotient (S.r i) (S.r (i + 1))
  /-- The source's matrix family `Mᵢ`, `i = 0, …, λ`. -/
  M : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  /-- The source's base case: `M₀` is the `2 × 2` identity matrix. -/
  M_zero : M 0 = 1
  /-- The source's one-step transition matrix `!![0, 1; 1, -q' ]`. -/
  trans : ℤ → Matrix (Fin 2) (Fin 2) ℤ
  /-- The recursion `M (i+1) = trans (q (i+1)) * M i` of the source's product definition. -/
  step : ∀ i, M (i + 1) = trans (q (i + 1)) * M i

variable {S : ReconstructionState n b}

/-- Entrywise specification of the transition matrix: `!![0, 1; 1, -q]` has entries `0`, `1`, `1`,
`-q`. This is the companion that the determinant and product statements consume, so those never
have to unfold `EeaMatrix.transMat` by hand. -/
theorem EeaMatrix.transMat_apply (q' : ℤ) :
    EeaMatrix.transMat q' 0 0 = 0 ∧ EeaMatrix.transMat q' 0 1 = 1 ∧
      EeaMatrix.transMat q' 1 0 = 1 ∧ EeaMatrix.transMat q' 1 1 = -q' :=
  sorry

/-- The defining projection of the quotient column: `q i = ⌊r i / r (i+1)⌋`. This is the structure
companion that attaches the source's quotient to the EEA table without unfolding the field. -/
theorem EeaMatrix.q_eq' (M : EeaMatrix S) (i : ℕ) :
    M.q i = eeaQuotient (S.r i) (S.r (i + 1)) :=
  M.q_eq i

/-- The source's base case as a companion: `M₀` is the `2 × 2` identity matrix. -/
theorem EeaMatrix.M_zero_eq (M : EeaMatrix S) : M.M 0 = 1 :=
  M.M_zero

/-- The one-step transition companion: `M (i+1) = !![0, 1; 1, -qᵢ₊₁] * M i`. -/
theorem EeaMatrix.step_eq (M : EeaMatrix S) (i : ℕ) :
    M.M (i + 1) = M.trans (M.q (i + 1)) * M.M i :=
  M.step i

/-- The complete source construction of `Mᵢ`: the family defined concretely from the quotient
column `q` by `M 0 = 1` and `M (i + 1) = !![0, 1; 1, -q (i + 1)] * M i`, i.e. the source's product
`!![0, 1; 1, -qᵢ] ⋯ !![0, 1; 1, -q₁]`. -/
def EeaMatrix.product (q : ℕ → ℤ) (i : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Nat.rec 1 (fun j Mj => EeaMatrix.transMat (q (j + 1)) * Mj) i

variable {n b : ℕ}

/-- A complete source-facing predicate for the coefficient matrix family of Definition 4.2.2: `M₀`
is the identity, `M` is the source's recursive transition product, and every `Mᵢ` is the
coefficient table `!![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]`. -/
def EeaMatrix.IsCoefficientFamily (S : ReconstructionState n b) (M : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (q : ℕ → ℤ) (trans : ℤ → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M 0 = 1 ∧ (∀ i, M (i + 1) = trans (q (i + 1)) * M i) ∧
    ∀ i, M i = !![S.s i, S.t i; S.s (i + 1), S.t (i + 1)]

/-- The read-off projection of `IsCoefficientFamily`: a coefficient family satisfies
`Mᵢ = !![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]` at every index. -/
theorem EeaMatrix.IsCoefficientFamily.entries_eq
    {M : ℕ → Matrix (Fin 2) (Fin 2) ℤ} {q : ℕ → ℤ}
    {trans : ℤ → Matrix (Fin 2) (Fin 2) ℤ}
    (h : EeaMatrix.IsCoefficientFamily S M q trans) (i : ℕ) :
    M i = !![S.s i, S.t i; S.s (i + 1), S.t (i + 1)] :=
  h.2.2 i

/-- The recursion projection of `IsCoefficientFamily`. -/
theorem EeaMatrix.IsCoefficientFamily.step_eq
    {M : ℕ → Matrix (Fin 2) (Fin 2) ℤ} {q : ℕ → ℤ}
    {trans : ℤ → Matrix (Fin 2) (Fin 2) ℤ}
    (h : EeaMatrix.IsCoefficientFamily S M q trans) (i : ℕ) :
    M (i + 1) = trans (q (i + 1)) * M i :=
  h.2.1 i

/-- The concrete recursive product `EeaMatrix.product q` satisfies the source's initial condition
`M₀ = 1` and one-step recursion. -/
theorem EeaMatrix.product_spec (q : ℕ → ℤ) :
    EeaMatrix.product q 0 = 1 ∧
      ∀ i, EeaMatrix.product q (i + 1) = EeaMatrix.transMat (q (i + 1)) * EeaMatrix.product q i :=
  sorry

/-- The coefficient family of the row space of `S` (a matrix family with no matrix equality
assumption on `S`) is exactly the concrete recursive product of its transitions. -/
theorem EeaMatrix.coefficientFamily_iff_product (q : ℕ → ℤ) :
    EeaMatrix.IsCoefficientFamily S (EeaMatrix.product q) q EeaMatrix.transMat ↔
      ∀ i, EeaMatrix.product q i = !![S.s i, S.t i; S.s (i + 1), S.t (i + 1)] :=
  sorry

/-- The source read-off for a coefficient family: `Mᵢ = !![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]` for every index,
when `M` is the source's recursive transition product and the columns of `S` satisfy the EEA
recurrences. -/
theorem EeaMatrix.matrixEntries_eq (q : ℕ → ℤ)
    (hq : ∀ i, eeaQuotient (S.r i) (S.r (i + 1)) * S.r (i + 1) + S.r (i + 2) = S.r i)
    (hs : ∀ i, eeaQuotient (S.r i) (S.r (i + 1)) * S.s (i + 1) + S.s (i + 2) = S.s i)
    (ht : ∀ i, eeaQuotient (S.r i) (S.r (i + 1)) * S.t (i + 1) + S.t (i + 2) = S.t i)
    (hq_eq : ∀ i, q i = eeaQuotient (S.r i) (S.r (i + 1))) (i : ℕ) :
    EeaMatrix.product q i = !![S.s i, S.t i; S.s (i + 1), S.t (i + 1)] :=
  sorry

/-- The structure floor: an explicit construction of `EeaMatrix S` from the quotient column `q`
(together with its specification). The matrix family is the concrete source product
`EeaMatrix.product q`, the transition is `EeaMatrix.transMat`, and no read-off is assumed. No
instance declaration or registration mentions `EeaMatrix`. -/
def EeaMatrix.ofTable (S : ReconstructionState n b) (q : ℕ → ℤ)
    (hq : ∀ i, q i = eeaQuotient (S.r i) (S.r (i + 1))) : EeaMatrix S where
  q := q
  q_eq := hq
  M := EeaMatrix.product q
  M_zero := (EeaMatrix.product_spec q).1
  trans := EeaMatrix.transMat
  step := (EeaMatrix.product_spec q).2
end RationalReconstruction

end
