/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1_EuclidSequence

set_option autoImplicit false

/-!
# The two-register trace of Euclid's algorithm (Algorithm 4.1.1)

Source (Shoup, §4.1). On input `a ≥ b ≥ 0`, Euclid's algorithm sets `r ← a`, `r' ← b`, and
while `r' ≠ 0` replaces `(r, r')` by `(r', r mod r')`; it then outputs `d = r`.

The observable algorithm trace is bundled here as `EuclidSequence.euclid`: the two register
functions `E.r` and `E.r'`, the number `E.stepCount` of loop iterations, the initialization and
transition laws, the stop condition `E.r' E.stepCount = 0`, and the statement that these are the
computed values (the current register is the remainder column `EuclidSequence.remainder a b n`,
the next register is `EuclidSequence.remainder a b (n + 1)`). The gcd correctness
`E.r E.stepCount = Nat.gcd a b` is **not** a field of the trace; it is a companion theorem
(`EuclidSequence.euclid.gcd_eq_last`) proved from Theorem 4.1.1.

Statements only: every proof and law obligation is `:= sorry`.
-/

@[expose] public section

namespace EuclidSequence

/-- Algorithm 4.1.1: the trace of Euclid's algorithm on `a ≥ b ≥ 0`, i.e. the two registers
`r` and `r'`, the loop iteration count `stepCount`, the initialization `r ← a`, `r' ← b` shared
with the remainder column, the loop step `(r, r') ← (r', r mod r')`, the stop condition
`r' = 0` after `stepCount` iterations, and the data ties to the computed remainder column. -/
structure euclid (a b : ℕ) (hab : b ≤ a) where
  /-- The first register: at iteration `n` it holds `remainder a b n`. -/
  r : ℕ → ℕ
  /-- The second register: at iteration `n` it holds `remainder a b (n + 1)`, i.e. the old first
  register's remainder after the division step. -/
  r' : ℕ → ℕ
  /-- The number of loop iterations, the source's `λ` when `b > 0` and `0` when `b = 0`. -/
  stepCount : ℕ
  /-- Concrete first-register data: `r` is the computed remainder column. -/
  r_def : r = remainder a b
  /-- Concrete second-register data: `r' n` is the shifted computed remainder column. -/
  r'_def : r' = fun n ↦ remainder a b (n + 1)
  /-- The per-iteration decomposition `r n = r' * (r / r') + r''`, the data behind the composite
  step `r'' ← r mod r'`, `(r, r') ← (r', r'')` when the divisor did not vanish. -/
  step_decomp : ∀ n < stepCount, r n = r' n * (r n / r' n) + r' (n + 1)
  /-- Concrete length data: `stepCount` is the computed step count. -/
  stepCount_def : ∀ (hz : ∃ n, remainder a b (n + 2) = 0),
    stepCount = EuclidSequence.stepCount a b hz
  /-- The source's initialization `r ← a`. -/
  r_zero : r 0 = a
  /-- The source's initialization `r' ← b`. -/
  r'_zero : r' 0 = b
  /-- The source's shift `(r, r') ← (r', r'')`, where `r'' ← r mod r'`. -/
  r_succ : ∀ n, r (n + 1) = r' n
  /-- The source's division step `r'' ← r mod r'`. -/
  r'_succ : ∀ n < stepCount, r' (n + 1) = r n % r' n
  /-- The source's loop condition `while r' ≠ 0`: the loop stops with `r'` vanishing. -/
  r'_stepCount : r' stepCount = 0
  /-- No earlier iteration terminates: `r' n ≠ 0` for `n < stepCount`. -/
  r'_minimal : ∀ n < stepCount, r' n ≠ 0

namespace euclid

/-- The current register of the trace is the computed remainder column. -/
theorem r_eq_remainder {a b : ℕ} {hab : b ≤ a} (E : euclid a b hab) (n : ℕ) :
    E.r n = remainder a b n :=
  sorry

/-- The next register of the trace is the shifted computed remainder column. -/
theorem r'_eq_remainder {a b : ℕ} {hab : b ≤ a} (E : euclid a b hab) (n : ℕ) :
    E.r' n = remainder a b (n + 1) :=
  sorry

/-- The trace length is the computed step count, for the requested vanishing-step witness. -/
theorem stepCount_eq {a b : ℕ} {hab : b ≤ a} (E : euclid a b hab)
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    E.stepCount = EuclidSequence.stepCount a b hz :=
  sorry

/-- The canonical remainder-sequence owner of a two-register trace, built from the trace's
concrete step count. -/
def toSeq {a b : ℕ} {hab : b ≤ a} (_ : euclid a b hab)
    (hz : ∃ n, remainder a b (n + 2) = 0) : EuclidSequenceData a b hab :=
  ofNat a b hab hz

/-- The remainder column of `toSeq E` is the trace's current register. -/
theorem toSeq_r {a b : ℕ} {hab : b ≤ a} (E : euclid a b hab)
    (hz : ∃ n, remainder a b (n + 2) = 0) (n : ℕ) :
    (toSeq E hz).r n = E.r n :=
  sorry

/-- The step count of `toSeq E` is the trace length. -/
theorem toSeq_stepCount {a b : ℕ} {hab : b ≤ a} (E : euclid a b hab)
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    (toSeq E hz).stepCount = E.stepCount :=
  sorry

/-- The bridge from the two-register trace to the canonical remainder-sequence owner: same
remainder column, same quotient column, same step count. -/
theorem toSeq_eq {a b : ℕ} {hab : b ≤ a} (E : euclid a b hab)
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    toSeq E hz = ofNat a b hab hz :=
  sorry

/-- The algorithm's output `d ← r`: the last value of the first register. -/
def output {a b : ℕ} {hab : b ≤ a} (E : euclid a b hab) : ℕ :=
  E.r E.stepCount

/-- The trace built from a known vanishing-step witness, with current register `remainder a b`,
next register `remainder a b (n + 1)` and length `stepCount a b hz`. -/
def ofWitness (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) : euclid a b hab where
  r := remainder a b
  r' := fun n ↦ remainder a b (n + 1)
  stepCount := EuclidSequence.stepCount a b hz
  r_def := rfl
  r'_def := rfl
  step_decomp := sorry
  stepCount_def := sorry
  r_zero := sorry
  r'_zero := sorry
  r_succ := sorry
  r'_succ := sorry
  r'_stepCount := sorry
  r'_minimal := sorry

/-- The trace built from a canonical remainder-sequence owner. -/
def ofSeq (a b : ℕ) (hab : b ≤ a) (S : EuclidSequenceData a b hab) : euclid a b hab where
  r := S.r
  r' := fun n ↦ S.r (n + 1)
  stepCount := S.stepCount
  r_def := sorry
  r'_def := sorry
  step_decomp := sorry
  stepCount_def := sorry
  r_zero := sorry
  r'_zero := sorry
  r_succ := sorry
  r'_succ := sorry
  r'_stepCount := sorry
  r'_minimal := sorry

/-- For `b > 0` and `b ≤ a` the two-register trace of Euclid's algorithm is constructed from
the canonical positive-input sequence `seqOfPos`. -/
noncomputable def ofPos {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) : euclid a b hab :=
  ofSeq a b hab (seqOfPos hb hab)

end euclid

end EuclidSequence
