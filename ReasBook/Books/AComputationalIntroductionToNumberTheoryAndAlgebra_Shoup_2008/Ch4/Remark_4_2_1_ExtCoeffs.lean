/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_1_1_Trace

set_option autoImplicit false

/-!
# The coefficient columns of the extended Euclidean loop

The computable coefficient columns `s`, `t` of the extended Euclidean scheme of Theorem 4.3,
read off the six-register recursion `stepRegister` of Algorithm 4.2.1. These are pure data and
are shared by the extended Euclidean trace (`Ch4.Remark_4_2_1_ExtEuclidTrace`) and the
six-register trace (`Ch4.Algorithm_4_2_1_Trace`).
-/

@[expose] public section

namespace EuclidSequence.ExtEuclidTrace

/-- The source's six-register loop, as concrete computable data, with initial values
`(1, 0, 0, 1)` for `(s, s', t, t')` and the simultaneous update
`(r, s, t, r', s', t') ← (r', s', t', r mod r', s - s' * (r / r'), t - t' * (r / r'))`,
where `r / r'` is truncated integer division. Transcribed from Algorithm 4.2.1. -/
def extStep : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | (r, s, t, r', s', t') => (r', s', t', r % r', s - s' * (r / r'), t - t' * (r / r'))

/-- The six-register loop after `n` iterations, from the initial registers `(a, 1, 0, b, 0, 1)`;
computable concrete data. -/
def extRegister (a b : ℕ) : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => ((a : ℤ), 1, 0, (b : ℤ), 0, 1)
  | k + 1 => extStep (extRegister a b k)

/-- The computable coefficient columns `s`, `t` of the extended Euclidean loop: the `s`- and
`t`-registers of the concrete six-register recursion. -/
def extCoeffs (a b : ℕ) : (ℕ → ℤ) × (ℕ → ℤ) :=
  (fun n ↦ (extRegister a b n).2.1, fun n ↦ (extRegister a b n).2.2.1)

/-- The `s`-register column of the extended Euclidean loop: `s 0 = 1`, `s 1 = 0` and
`s (n+2) = s n - s (n+1) * q n`. -/
def extS (a b : ℕ) : ℕ → ℤ := (extCoeffs a b).1

/-- The `t`-register column of the extended Euclidean loop: `t 0 = 0`, `t 1 = 1` and
`t (n+2) = t n - t (n+1) * q n`. -/
def extT (a b : ℕ) : ℕ → ℤ := (extCoeffs a b).2

/-- The coefficient pair factors into its two columns `extS` and `extT`. -/
theorem extCoeffs_eq_pair (a b : ℕ) : extCoeffs a b = (extS a b, extT a b) :=
  sorry

end EuclidSequence.ExtEuclidTrace
