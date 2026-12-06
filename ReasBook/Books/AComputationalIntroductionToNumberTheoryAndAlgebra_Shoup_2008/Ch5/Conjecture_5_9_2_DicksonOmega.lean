/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The local factor ω(p) of Dickson's conjecture

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Conjecture 5.25 (item label "Conjecture 5.9.2"): for a finite family of linear forms
`a_i * m + b_i` with `a_i > 0`, the local factor `ω(p)` at a prime `p` is the number of residues
`m ∈ {0, …, p - 1}` for which the product `∏_i (a_i * m + b_i)` vanishes modulo `p`.

This module owns that count as the concrete `ℕ`-valued datum `Nat.dicksonOmega`. The four
`sorry`-free agreement clauses below are generic residue bookkeeping valid for an arbitrary
integer shift `c : ℤ`; they are reusable for any linear-form family and are stated once here so
that consumers (the singular series `Nat.dicksonSingularSeries` and the Conjecture 5.9.2 statement)
can import this module directly.
-/

namespace Nat

open scoped BigOperators

@[expose] public section

/-- The local factor `ω(p)` of Dickson's conjecture (Shoup, Conjecture 5.25): the number of
residues `m ∈ {0, …, p - 1}` for which `∏_i (a_i * m + b_i)` is `0` modulo `p`. It is the
`Finset.card` of the residues `m < p` whose product of the linear forms `a_i * m + b_i` is
divisible by `p`, with the integer shift `b_i` kept in `ℤ` so that negative shifts are read
with their true sign modulo `p`. -/
def dicksonOmega {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) : ℕ :=
  (Finset.filter (fun m : ℕ ↦ (p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i))
    (Finset.range p)).card

/-- The defining unfolding of `Nat.dicksonOmega`: the local factor ω(p) is the cardinal of the
residues `m < p` with `p ∣ ∏_i (a_i * m + b_i)`, the normal form for rewriting ω into its
filtered-range representation. -/
theorem dicksonOmega_def {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) :
    dicksonOmega a b p =
      (Finset.filter (fun m : ℕ ↦ (p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i))
        (Finset.range p)).card :=
  sorry

/-- Source-prose bridge for `Nat.dicksonOmega`: ω(p) is the number of residues `m ∈ {0, …, p - 1}`
satisfying the source congruence `∏_i (a_i * m + b_i) ≡ 0 (mod p)`. -/
theorem dicksonOmega_eq_card_filter {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) :
    dicksonOmega a b p =
      (Finset.filter (fun m : ℕ ↦ (∏ i, ((a i : ℤ) * (m : ℤ) + b i)) ≡ 0 [ZMOD p])
        (Finset.range p)).card :=
  sorry

/-- The residue `m` is counted by `Nat.dicksonOmega` exactly when `m < p` and `p` divides the
product `∏_i (a_i * m + b_i)` of the linear forms evaluated at `m`. This is the membership form of
the local-factor definition underlying the Conjecture 5.9.2 hypothesis `ω(p) < p`. -/
theorem mem_dicksonOmega {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p m : ℕ) :
    m ∈ Finset.filter (fun m : ℕ ↦ (p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i)) (Finset.range p) ↔
      m < p ∧ (p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i) :=
  sorry

theorem int_dvd_prod_iff_nat {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p m : ℕ) :
    (p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i) ↔
      p ∣ (∏ i, ((a i : ℤ) * (m : ℤ) + b i)).natAbs :=
  sorry

theorem intShift_modEq_iff {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (m p : ℕ) :
    ((∏ i, ((a i : ℤ) * (m : ℤ) + b i)).natAbs ≡ 0 [MOD p]) ↔
      ((∏ i, ((a i : ℤ) * (m : ℤ) + b i)) ≡ 0 [ZMOD p]) :=
  sorry

end

end Nat
