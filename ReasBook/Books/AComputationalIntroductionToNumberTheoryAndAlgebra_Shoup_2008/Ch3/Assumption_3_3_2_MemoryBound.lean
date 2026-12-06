/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_10_1_MemoryBound

/-!
# Assumption 3.3.2: polynomially bounded magnitude of numbers stored in RAM memory

The source's §3.2 "Machine models and complexity theory" closes its definition of polynomial time
with a *standing modelling requirement* (source Assumption 3.3.2): "we also require that for a
polynomial-time algorithm, all numbers stored in memory are at most `a' n^{b'} + c'` in absolute
value, for some constants `a'`, `b'`, and `c'`." The source stresses that this is an extra
restriction, not a consequence of polynomial running time: without it a program could manipulate
huge numbers while being charged one unit per operation (see §3.6).

The chapter already owns the running-time growth class `Ch3.IsPolynomialTime` (Remark 3.3.5,
polynomial bound on the number of executed instructions) and the fixed-bit-length realism predicate
`Ch3.IsBoundedCellLength` (Remark 3.10.1). The present requirement is a distinct condition — a
*polynomial-in-input-size bound on the magnitude* of every stored integer — so it is named here as
its own predicate.

This module is the reusable foundation: the `Prop`-valued predicate
`Ch3.IsPolynomialMemoryBound` over an explicit input size `n : ℕ` and memory state `s : ℕ → ℤ` (the
chapter's RAM stores `memory : ℕ → ℤ`, see `Machine.RAM`), together with its defining unfolding,
its definitional normal form, its monotonicity in the input size, and the two bridges that connect
it to `Ch3.IsPolynomialTime` and to `Ch3.IsBoundedCellLength`. The constants `a`, `b`, `c` are
existentially quantified exactly as in `Ch3.IsPolynomialTime`; the input size is a caller-supplied
modelling quantity, so it is an explicit parameter, never a registered instance.
-/

public section

namespace Ch3

/-- Assumption 3.3.2: the source's polynomial memory requirement, namely that for a polynomial-time
algorithm every number stored in memory is at most `a' n^{b'} + c'` in absolute value for some
constants `a'`, `b'`, and `c'`. Stated as a `Prop`-valued predicate of the input size `n : ℕ` (the
number of memory cells used to represent the input, per Remark 3.3.5) and the memory state
`s : ℕ → ℤ` (the chapter's RAM memory carrier, see `Machine.RAM.memory`): every cell content
`s addr` satisfies `|s addr| ≤ a * n ^ b + c` for some `a`, `b`, `c : ℕ`.

This is a *standing requirement* on which computations count as polynomial time, not a theorem about
polynomial running time; being a noncanonical modelling convention, it is supplied by the caller as
an explicit hypothesis and is deliberately not a typeclass. -/
def IsPolynomialMemoryBound (n : ℕ) (s : ℕ → ℤ) : Prop :=
  ∃ a b c : ℕ, ∀ addr : ℕ, (s addr).natAbs ≤ a * n ^ b + c

/-- Assumption 3.3.2, unfolding: a memory state `s` is polynomially bounded at input size `n`
exactly when there are constants `a`, `b`, and `c` with `|s addr| ≤ a * n ^ b + c` for every
address `addr`. This is the normal form downstream users rewrite with instead of unfolding the
definition by hand. -/
theorem isPolynomialMemoryBound_iff (n : ℕ) (s : ℕ → ℤ) :
    IsPolynomialMemoryBound n s ↔ ∃ a b c : ℕ, ∀ addr : ℕ, (s addr).natAbs ≤ a * n ^ b + c :=
  sorry

/-- Assumption 3.3.2, definitional form: `IsPolynomialMemoryBound n s` is the existential
polynomial magnitude bound `∃ a b c : ℕ, ∀ addr : ℕ, |s addr| ≤ a * n ^ b + c`. This is the
`_def` companion recording the definitional equality of the predicate, in the style used by the
chapter's other modelling predicates. -/
theorem isPolynomialMemoryBound_def (n : ℕ) (s : ℕ → ℤ) :
    IsPolynomialMemoryBound n s =
      (∃ a b c : ℕ, ∀ addr : ℕ, (s addr).natAbs ≤ a * n ^ b + c) :=
  sorry

/-- Assumption 3.3.2, monotonicity in the input size: the memory requirement is preserved under
passing to a larger input size `n ≤ n'`. This makes the hypothesis usable for transport between
input sizes, mirroring `Ch3.IsBoundedCellLength.mono`. -/
theorem IsPolynomialMemoryBound.mono {n n' : ℕ} {s : ℕ → ℤ}
    (h : IsPolynomialMemoryBound n s) (hle : n ≤ n') :
    IsPolynomialMemoryBound n' s :=
  sorry

/-- Assumption 3.3.2, bridge to the chapter's running-time growth class: `s` is polynomially
bounded in magnitude at input size `n` exactly when there are constants `a`, `b`, and `c` such that
the polynomial `a * n ^ b + c` is itself polynomial time in the sense of `Ch3.IsPolynomialTime`
(as a constant bound function) and dominates every stored magnitude `|s addr|` at `n`. The source's
literal constant `a n^b + c` is kept explicit here, so the `0 ^ b` case is genuine and the bridge
records exactly the polynomial magnitude shape rather than an order-of-growth class. -/
theorem isPolynomialMemoryBound_iff_polynomialTime (n : ℕ) (s : ℕ → ℤ) :
    IsPolynomialMemoryBound n s ↔
      ∃ a b c : ℕ,
        IsPolynomialTime (fun _ : ℕ => a * n ^ b + c) ∧
          ∀ addr : ℕ, (s addr).natAbs ≤ a * n ^ b + c :=
  sorry

/-- Assumption 3.3.2, uniform-dominating form of the running-time bridge: `s` is polynomially
bounded in magnitude at input size `n` exactly when some polynomial-time bound function `g : ℕ → ℕ`
dominates every stored magnitude `|s addr|` at `n`. Here the polynomial-time guarantee is placed on
`g` rather than on the numeric constant, which is the reading used when the memory restriction is
passed along with a running-time estimate. -/
theorem isPolynomialMemoryBound_iff_exists_polynomialTime_bound (n : ℕ) (s : ℕ → ℤ) :
    IsPolynomialMemoryBound n s ↔
      ∃ g : ℕ → ℕ, IsPolynomialTime g ∧ ∀ addr : ℕ, (s addr).natAbs ≤ g n :=
  sorry

/-- Assumption 3.3.2, bridge to the chapter's cell-length realism predicate: a memory state
polynomially bounded in magnitude at input size `n` is, for each choice of the constants `a`, `b`,
`c` witnessing the bound, uniformly bit-length bounded by `Nat.size (a * n ^ b + c)`. This connects
the magnitude requirement to `Ch3.IsBoundedCellLength`, the fixed-cell-length surface used by the
§3.6 realism discussion (Remark 3.10.1). -/
theorem isPolynomialMemoryBound_iff_isBoundedCellLength (n : ℕ) (s : ℕ → ℤ) :
    IsPolynomialMemoryBound n s ↔
      ∃ a b c : ℕ,
        IsBoundedCellLength (Nat.size (a * n ^ b + c)) s ∧
          ∀ addr : ℕ, (s addr).natAbs ≤ a * n ^ b + c :=
  sorry

end Ch3

end
