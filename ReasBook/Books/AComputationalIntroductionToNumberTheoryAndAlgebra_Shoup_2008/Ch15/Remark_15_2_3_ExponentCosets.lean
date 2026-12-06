/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The exponent coset lattice `qℤ^k` of the second stage of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*. The Gaussian-elimination step of Algorithm
SEDL produces integer coefficients `cᵢ` whose combined exponent vector
`(e₁, …, e_k) := ∑ᵢ cᵢ vᵢ` lies in `qℤ^k`, the `k`-fold product of the principal ideal `(q) ⊆ ℤ`.
This module owns that ambient submodule, its coordinatewise and scalar-multiple recognizers, and
the finite-dimensional dependence fact behind the Gaussian-elimination step.
-/

open Finset

public section

namespace Ch15

/-- The exponent coset lattice `qℤ^k`: the product, over the prime indices `j : Fin k`, of the
principal ideal `(q) ⊆ ℤ`. Membership is coordinatewise divisibility by `q`. -/
def sedlExponentCosets (q : ℤ) (k : ℕ) : Submodule ℤ (Fin k → ℤ) :=
  Submodule.pi Set.univ (fun _ ↦ Ideal.span {q})

/-- Companion for `sedlExponentCosets`: a vector lies in `qℤ^k` exactly when every coordinate is
divisible by `q`. -/
theorem sedlExponentCosets_mem_iff (q : ℤ) (k : ℕ) (e : Fin k → ℤ) :
    e ∈ sedlExponentCosets q k ↔ ∀ j, q ∣ e j :=
  sorry

/-- Source notation bridge for `qℤ^k`: `e = q • w` for an integer vector `w` exactly when
`e ∈ qℤ^k`. -/
theorem mem_sedlExponentCosets_iff (q : ℤ) (k : ℕ) (e : Fin k → ℤ) :
    (∃ w : Fin k → ℤ, e = q • w) ↔ e ∈ sedlExponentCosets q k :=
  sorry

/-- Gaussian elimination over `ZMod q`: for a prime `q`, every `k + 1`-member family of exponent
vectors `v : Fin (k + 1) → Fin k → ℤ` admits an integer coefficient vector `c : Fin (k + 1) → ℤ`,
not all zero, whose reduced weighted sum `∑ᵢ cᵢ v̄ᵢ` vanishes in `(ZMod q)^k`. -/
theorem exists_sedlCoefficient_dependence (q : ℕ) [Fact q.Prime] (k : ℕ)
    (v : Fin (k + 1) → Fin k → ℤ) :
    ∃ c : Fin (k + 1) → ℤ, c ≠ 0 ∧
      ∑ i, (c i : ZMod q) • (fun j ↦ ((v i j : ℤ) : ZMod q)) = 0 :=
  sorry

end Ch15

end
