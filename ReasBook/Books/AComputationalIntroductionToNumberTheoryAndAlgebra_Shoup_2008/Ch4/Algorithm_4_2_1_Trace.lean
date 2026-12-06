/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_2_1_ExtEuclidTrace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_2_2_ExtendedEuclid
public import Mathlib.Data.Int.GCD

set_option autoImplicit false

/-!
# The six-register trace of the extended Euclidean algorithm

Source (Shoup, §4.2, Algorithm 4.2.1). On input integers `a ≥ b ≥ 0` the extended Euclidean
algorithm initializes `r ← a`, `r' ← b`, `s ← 1`, `s' ← 0`, `t ← 0`, `t' ← 1` and, while
`r' ≠ 0`, sets `q ← ⌊r / r'⌋`, `r'' ← r mod r'` and
`(r, s, t, r', s', t') ← (r', s', t', r'', s - s' * q, t - t' * q)`; finally it outputs
`d ← r`, `s`, `t`, with `d = gcd(a, b)` and `a * s + b * t = d`.

The owner `ExtendedEuclidTrace a b hab` bundles the six integer register columns, the quotient
and remainder columns `q`, `r''`, and the iteration count `stepCount` as concrete data, together
with the source's initialization, loop-step, stop and minimality laws. The gcd and Bézout claims
are never fields; they are companion theorems. Only `Prop`-valued laws are deferred: the concrete
data are given by the computable register recursion `stepRegister`.

The source's `r` and `r'` are nonnegative, so they are taken valued in `ℤ` (matching the source's
integer algorithm); `s`, `s'`, `t`, `t'` can have either sign.
-/

@[expose] public section

namespace EuclidSequence

/-- The source's six-register loop, as concrete computable data, with initial values
`(1, 0, 0, 1)` for `(s, s', t, t')` and the simultaneous update
`(r, s, t, r', s', t') ← (r', s', t', r mod r', s - s' * (r / r'), t - t' * (r / r'))`
where `r / r'` is truncated integer division (agreeing with `⌊r / r'⌋` on nonnegative `r`, `r'`).
Once `r'` vanishes the registers are frozen, so after `λ` iterations the output triple
`(r, s, t)` is the source's output. -/
def stepTuple : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | registers@(r, s, t, r', s', t') =>
    if r' = 0 then registers
    else (r', s', t', r % r', s - s' * (r / r'), t - t' * (r / r'))

/-- The source's six-register loop after `n` iterations: `stepTuple` iterated `n` times starting
from `(a, 1, 0, b, 0, 1)`. This is computable concrete data. -/
def stepRegister (a b : ℕ) : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => ((a : ℤ), 1, 0, (b : ℤ), 0, 1)
  | k + 1 => stepTuple (stepRegister a b k)

/-- The `r`-register of the source's loop after `n` iterations. -/
def regR (a b n : ℕ) : ℤ := (stepRegister a b n).1

/-- The `s`-register of the source's loop after `n` iterations. -/
def regS (a b n : ℕ) : ℤ := (stepRegister a b n).2.1

/-- The `t`-register of the source's loop after `n` iterations. -/
def regT (a b n : ℕ) : ℤ := (stepRegister a b n).2.2.1

/-- The `r'`-register of the source's loop after `n` iterations. -/
def regR' (a b n : ℕ) : ℤ := (stepRegister a b n).2.2.2.1

/-- The `s'`-register of the source's loop after `n` iterations. -/
def regS' (a b n : ℕ) : ℤ := (stepRegister a b n).2.2.2.2.1

/-- The `t'`-register of the source's loop after `n` iterations. -/
def regT' (a b n : ℕ) : ℤ := (stepRegister a b n).2.2.2.2.2

/-- The quotient column `⌊r / r'⌋` read off the source's loop at iteration `n`. -/
def regQ (a b n : ℕ) : ℤ := regR a b n / regR' a b n

/-- The remainder column `r'' = r mod r'` read off the source's loop at iteration `n`. -/
def regR'' (a b n : ℕ) : ℤ := regR a b n % regR' a b n

/-- The six-register extended Euclidean trace on `a ≥ b ≥ 0`. Besides the source's six registers
`r`, `r'`, `s`, `s'`, `t`, `t'` it stores the quotient column `q`, the remainder column `r''`,
and the iteration count `stepCount` (the source's `λ`). The `Prop`-valued fields record the
displayed initialization, the per-iteration quotient/remainder and simultaneous update, the
stopping and minimality conditions, and the concrete ties to the computable register recursion
`stepRegister`. -/
structure ExtendedEuclidTrace (a b : ℕ) (hab : b ≤ a) where
  /-- The register `r` of the source's loop. -/
  r : ℕ → ℤ
  /-- The register `r'` of the source's loop. -/
  r' : ℕ → ℤ
  /-- The register `s` of the source's loop. -/
  s : ℕ → ℤ
  /-- The register `s'` of the source's loop. -/
  s' : ℕ → ℤ
  /-- The register `t` of the source's loop. -/
  t : ℕ → ℤ
  /-- The register `t'` of the source's loop. -/
  t' : ℕ → ℤ
  /-- The quotient column `q n = ⌊r n / r' n⌋` computed in the `n`-th loop iteration. -/
  q : ℕ → ℤ
  /-- The intermediate remainder `r''` of the `n`-th iteration. -/
  r'' : ℕ → ℤ
  /-- The number `λ` of loop iterations performed. -/
  stepCount : ℕ
  /-- Initialization `r ← a`. -/
  r_zero : r 0 = (a : ℤ)
  /-- Initialization `r' ← b`. -/
  r'_zero : r' 0 = (b : ℤ)
  /-- Initialization `s ← 1`. -/
  s_zero : s 0 = 1
  /-- Initialization `s' ← 0`. -/
  s'_zero : s' 0 = 0
  /-- Initialization `t ← 0`. -/
  t_zero : t 0 = 0
  /-- Initialization `t' ← 1`. -/
  t'_zero : t' 0 = 1
  /-- The quotient step `q ← ⌊r / r'⌋` at each iteration `n < stepCount`. -/
  q_eq : ∀ n < stepCount, q n = r n / r' n
  /-- The remainder step `r'' ← r mod r'` at each iteration `n < stepCount`. -/
  r''_eq : ∀ n < stepCount, r'' n = r n % r' n
  /-- The simultaneous update of the six registers at each iteration `n < stepCount`. -/
  step : ∀ n < stepCount,
    r (n + 1) = r' n ∧ r' (n + 1) = r'' n ∧ s (n + 1) = s' n ∧
      s' (n + 1) = s n - s' n * q n ∧ t (n + 1) = t' n ∧ t' (n + 1) = t n - t' n * q n
  /-- The loop condition `while r' ≠ 0` stops with `r' stepCount = 0`. -/
  r'_stepCount : r' stepCount = 0
  /-- Minimality: every earlier divisor `r' n` with `n < stepCount` is nonzero. -/
  minimal : ∀ n < stepCount, r' n ≠ 0
  /-- Concrete data tie: the registers before the stop are those of the computable recursion. -/
  eq_rec : ∀ n ≤ stepCount, r n = regR a b n ∧ r' n = regR' a b n ∧
    s n = regS a b n ∧ s' n = regS' a b n ∧ t n = regT a b n ∧ t' n = regT' a b n
  /-- Concrete data tie: the quotient column is the recursion's quotient column. -/
  q_def : ∀ n, n < stepCount → q n = regQ a b n
  /-- Concrete data tie: the remainder column is the recursion's remainder column. -/
  r''_def : ∀ n, n < stepCount → r'' n = regR'' a b n

namespace ExtendedEuclidTrace

open EuclidSequence

variable {a b : ℕ} {hab : b ≤ a}

/-- The canonical six-register trace: the concrete register recursion `stepRegister`, its
quotient and remainder columns, and the step count of Theorem 4.1.1. -/
def canonical (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) : ExtendedEuclidTrace a b hab where
  r := regR a b
  r' := regR' a b
  s := regS a b
  t := regT a b
  s' := regS' a b
  t' := regT' a b
  q := regQ a b
  r'' := regR'' a b
  stepCount := EuclidSequence.stepCount a b hz
  r_zero := sorry
  r'_zero := sorry
  s_zero := sorry
  s'_zero := sorry
  t_zero := sorry
  t'_zero := sorry
  q_eq := sorry
  r''_eq := sorry
  step := sorry
  r'_stepCount := sorry
  minimal := sorry
  eq_rec := sorry
  q_def := sorry
  r''_def := sorry

/-- The algorithm's output `d ← r`: the last value of the register `r`. -/
def output (_E : ExtendedEuclidTrace a b hab) : ℤ :=
  _E.r _E.stepCount

/-- The output coefficient `s`. -/
def outS (_E : ExtendedEuclidTrace a b hab) : ℤ :=
  _E.s _E.stepCount

/-- The output coefficient `t`. -/
def outT (_E : ExtendedEuclidTrace a b hab) : ℤ :=
  _E.t _E.stepCount

/-- The output register `r` is the gcd of the inputs. -/
theorem output_eq_natGcd (E : ExtendedEuclidTrace a b hab) :
    E.output = (Nat.gcd a b : ℤ) :=
  sorry

/-- The Bézout identity `a * s + b * t = d` for the algorithm's output. -/
theorem bezout (E : ExtendedEuclidTrace a b hab) :
    (a : ℤ) * E.outS + (b : ℤ) * E.outT = E.output :=
  sorry

/-- The output triple is a signed Bézout certificate in the sense of `ExtendedEuclid`. -/
theorem output_certificate (E : ExtendedEuclidTrace a b hab) :
    ExtendedEuclid.IsCertificate (a : ℤ) (b : ℤ) E.output E.outS E.outT :=
  sorry

/-- The output triple as an `ExtendedEuclid` structure. -/
noncomputable def toExtendedEuclid (E : ExtendedEuclidTrace a b hab) :
    ExtendedEuclid (a : ℤ) (b : ℤ) where
  d := E.output
  s := E.outS
  t := E.outT
  gcd_eq := sorry
  bezout := sorry

/-- The remainder column is the remainder sequence of Theorem 4.1.1. -/
theorem r_eq_remainder (E : ExtendedEuclidTrace a b hab) (n : ℕ) (hn : n ≤ E.stepCount) :
    E.r n = (remainder a b n : ℤ) :=
  sorry

/-- The shifted remainder column is the shifted remainder sequence of Theorem 4.1.1. -/
theorem r'_eq_remainder (E : ExtendedEuclidTrace a b hab) (n : ℕ) (hn : n ≤ E.stepCount) :
    E.r' n = (remainder a b (n + 1) : ℤ) :=
  sorry

/-- The quotient column is the quotient column of Theorem 4.1.1. -/
theorem q_eq_quotient (E : ExtendedEuclidTrace a b hab) (n : ℕ) (hn : n < E.stepCount) :
    E.q n = (quotient a b n : ℤ) :=
  sorry

end ExtendedEuclidTrace

end EuclidSequence
