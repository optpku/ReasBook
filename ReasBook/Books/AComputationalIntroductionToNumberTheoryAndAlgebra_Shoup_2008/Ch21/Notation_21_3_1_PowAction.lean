/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Operations
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Nat.GCD.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_7_PowAction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_3_Exponents

/-!
# The exponent locus `C(α)` of the σ-power action (Notation 21.3.1, reusable core)

Shoup, Section 21.2, defines for `α ∈ E` the set

  `C(α) := {k ∈ Z(r) : σ_k(α) = α^k}`,

where `Z(r)` is the set of positive integers `k` with `gcd(r, k) = 1` and `σ_k` is the
`Z_p`-algebra endomorphism of `E = Z_p[X] / (X^r - 1)` sending `ξ = [X]` to `ξ^k`.

This module owns the reusable core of that notion together with the element-side letter `D(k)`:
an abstract family of ring endomorphisms `σ : ℕ → E →+* E` (the `σ_k`) and a coprime-exponent
restriction (`PosZ r`, the repository spelling of `Z(r)`). It is the exponent-side companion to
`PowAction.locus` and is the primitive reused by the multiplicativity `Lemma 21.3.3` and the
cardinality bounds on `D(n)`.
-/

public section

universe u

variable {E : Type u} [CommRing E]

namespace PowAction

/-- The exponent locus `C(α) = {k : ℕ | k ∈ PosZ r ∧ σ k α = α ^ k}`: the set of exponents `k`
that are positive and coprime to `r` (i.e. `k ∈ Z(r)`) and for which the endomorphism
`σ k = σ_k` acts like the `k`-power map on `α`. This is the owner behind the exponent set `C(α)`
of Shoup's AKS analysis (Notation 21.3.1), stated for an abstract family of ring endomorphisms of
a commutative ring. -/
def C (σ : ℕ → E →+* E) (r : ℕ) (α : E) : Set ℕ :=
  {k | k ∈ PosZ r ∧ σ k α = α ^ k}

/-- The exponent locus with only the coprime restriction: `{k | r.Coprime k ∧ σ k α = α ^ k}`.
This is the formal superset of `C σ r α` that also admits the exponent `0` when `r = 1`; the
source set `C(α)` is recovered through `C_eq`. -/
def exponentLocus (σ : ℕ → E →+* E) (r : ℕ) (α : E) : Set ℕ :=
  {k | r.Coprime k ∧ σ k α = α ^ k}

/-- The AKS set `D(k) = {α ∈ E : σ k α = α ^ k}` of elements `α` on which the endomorphism
`σ k = σ_k` acts like the `k`-power map. This is the existing generic owner `PowAction.locus`,
named `D` for the source letter; the source's exponent restriction `k ∈ Z(r)` is a hypothesis at
use sites, not a condition on the elements of `D(k)`; Notation 21.3.1. -/
def D (σ : ℕ → E →+* E) (k : ℕ) : Set E :=
  locus (σ k) k

/-- Unfolding specification of `PowAction.exponentLocus`: `exponentLocus σ r α` is the set
comprehension `{k | r.Coprime k ∧ σ k α = α ^ k}`. -/
theorem exponentLocus_def (σ : ℕ → E →+* E) (r : ℕ) (α : E) :
    exponentLocus σ r α = {k | r.Coprime k ∧ σ k α = α ^ k} := sorry

/-- Membership companion for `PowAction.exponentLocus`, exposing the source's defining condition:
`k` lies in `exponentLocus σ r α` exactly when `k` is coprime to `r` and `σ k` acts like the
`k`-power map on `α`. -/
theorem mem_exponentLocus (σ : ℕ → E →+* E) (r k : ℕ) (α : E) :
    k ∈ exponentLocus σ r α ↔ r.Coprime k ∧ σ k α = α ^ k := sorry

/-- Unfolding specification of `C`: `C σ r α` is the source exponent set
`{k | k ∈ PosZ r ∧ σ k α = α ^ k}`. -/
theorem C_def (σ : ℕ → E →+* E) (r : ℕ) (α : E) :
    C σ r α = {k | k ∈ PosZ r ∧ σ k α = α ^ k} := sorry

/-- Membership companion for `C`, recovering the source set-builder
`{k ∈ Z(r) : σ_k(α) = α^k}`: `k ∈ C σ r α` exactly when `k` is positive, coprime to `r`, and
`σ k α = α ^ k`. -/
theorem mem_C_iff (σ : ℕ → E →+* E) (r k : ℕ) (α : E) :
    k ∈ C σ r α ↔ 0 < k ∧ r.Coprime k ∧ σ k α = α ^ k := sorry

/-- Bridge to the coprime-only core: the source set `C σ r α` is the exponent locus
`exponentLocus σ r α` intersected with the positive exponents. -/
theorem C_eq (σ : ℕ → E →+* E) (r : ℕ) (α : E) :
    C σ r α = exponentLocus σ r α ∩ PosZ r := sorry

/-- Bridge showing the source letter `D` is exactly the generic element locus `PowAction.locus`
applied to the endomorphism `σ k`: `D σ k = locus (σ k) k`. -/
theorem D_eq_locus (σ : ℕ → E →+* E) (k : ℕ) :
    D σ k = locus (σ k) k := sorry

/-- Membership companion for `D`, recovering the source set-builder `{α ∈ E : σ_k(α) = α^k}`:
`α ∈ D σ k` exactly when `σ k α = α ^ k`, with no coprimality condition on `k`. -/
theorem mem_D_iff (σ : ℕ → E →+* E) (k : ℕ) (α : E) :
    α ∈ D σ k ↔ σ k α = α ^ k := sorry

end PowAction

end
