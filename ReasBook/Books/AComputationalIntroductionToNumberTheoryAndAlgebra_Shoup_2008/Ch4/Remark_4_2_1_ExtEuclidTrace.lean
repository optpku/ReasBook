/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1_EuclidSequence
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_2_1_ExtCoeffs

set_option autoImplicit false

/-!
# The extended Euclidean remainder/coefficient trace

Source (Shoup, §4.2, the scheme of Theorem 4.3). On input `a ≥ b ≥ 0` the extended Euclidean
algorithm runs the Euclidean division loop while keeping the coefficient columns
`s 0 = 1`, `s 1 = 0`, `t 0 = 0`, `t 1 = 1`, and, at each step with quotient `q n`, replaces
`(s n, s (n+1))` by `(s (n+1), s n - s (n+1) * q n)` and similarly for `t`. It outputs
`d = r λ`, `s = s λ` and `t = t λ` with `d = gcd(a, b)` and `a * s + b * t = d`.

The reusable owner `ExtEuclidTrace.Trace a b hab` bundles the concrete remainder-sequence data
`EuclidSequenceData a b hab` with the integer coefficient columns `s`, `t : ℕ → ℤ` and the
initialization/transition laws. Only `Prop`-valued laws are deferred; the data are concrete.
-/

@[expose] public section

namespace EuclidSequence.ExtEuclidTrace

open EuclidSequence

/-- The extended Euclidean trace on `a ≥ b ≥ 0`: the basic remainder sequence together with the
coefficient columns `s` and `t`, initialized by `s 0 = 1`, `s 1 = 0`, `t 0 = 0`, `t 1 = 1` and
updated at each step `n < stepCount` by `s (n+2) = s n - s (n+1) * q n` and
`t (n+2) = t n - t (n+1) * q n`, where `q` is the quotient column of the remainder sequence. -/
structure Trace (a b : ℕ) (hab : b ≤ a) where
  /-- The underlying remainder/quotient sequence of Theorem 4.1.1. -/
  data : EuclidSequenceData a b hab
  /-- The coefficient column of `a` in the Bézout identity at each iteration. -/
  s : ℕ → ℤ
  /-- The coefficient column of `b` in the Bézout identity at each iteration. -/
  t : ℕ → ℤ
  /-- Initialization `s 0 = 1`. -/
  s_zero : s 0 = 1
  /-- Initialization `s 1 = 0`. -/
  s_one : s 1 = 0
  /-- Initialization `t 0 = 0`. -/
  t_zero : t 0 = 0
  /-- Initialization `t 1 = 1`. -/
  t_one : t 1 = 1
  /-- The coefficient step `s (n+2) = s n - s (n+1) * q n` for `n < stepCount`. -/
  s_step : ∀ n < data.stepCount, s (n + 2) = s n - s (n + 1) * (data.q n : ℤ)
  /-- The coefficient step `t (n+2) = t n - t (n+1) * q n` for `n < stepCount`. -/
  t_step : ∀ n < data.stepCount, t (n + 2) = t n - t (n + 1) * (data.q n : ℤ)

variable {a b : ℕ} {hab : b ≤ a}

/-- Construct the extended Euclidean trace from a remainder sequence and coefficient columns
satisfying the source's initialization and recurrence laws. -/
def ofSeq (a b : ℕ) (hab : b ≤ a) (S : EuclidSequenceData a b hab) (s t : ℕ → ℤ)
    (hs0 : s 0 = 1) (hs1 : s 1 = 0) (ht0 : t 0 = 0) (ht1 : t 1 = 1)
    (hs : ∀ n < S.stepCount, s (n + 2) = s n - s (n + 1) * (S.q n : ℤ))
    (ht : ∀ n < S.stepCount, t (n + 2) = t n - t (n + 1) * (S.q n : ℤ)) :
    Trace a b hab where
  data := S
  s := s
  t := t
  s_zero := hs0
  s_one := hs1
  t_zero := ht0
  t_one := ht1
  s_step := hs
  t_step := ht

/-- The underlying remainder sequence of the trace, carrying the computed remainder column,
quotient column and step count. -/
def toSeq (_E : Trace a b hab) : EuclidSequenceData a b hab :=
  _E.data

/-- The algorithm's output `d = r λ`: the last computed remainder. -/
def output (_E : Trace a b hab) : ℕ :=
  _E.data.r _E.data.stepCount

/-- The output coefficient `s = s λ`. -/
def outS (_E : Trace a b hab) : ℤ :=
  _E.s _E.data.stepCount

/-- The output coefficient `t = t λ`. -/
def outT (_E : Trace a b hab) : ℤ :=
  _E.t _E.data.stepCount

/-- The remainder column of the trace is the remainder sequence of Theorem 4.1.1. -/
theorem r_eq_data (E : Trace a b hab) (n : ℕ) : E.data.r n
    = (toSeq E).r n :=
  sorry

/-- The initialization of the remainder column: `r 0 = a`. -/
theorem r_zero (E : Trace a b hab) : E.data.r 0 = a :=
  sorry

/-- The initialization of the remainder column: `r 1 = b`. -/
theorem r_one (E : Trace a b hab) : E.data.r 1 = b :=
  sorry

/-- The output `d = r λ` is the gcd of the inputs. -/
theorem gcd_eq (E : Trace a b hab) : output E = Nat.gcd a b :=
  sorry

/-- The Bézout identity at the end of the loop: `a * s λ + b * t λ = r λ`, i.e. the output
`d = r λ` is an integer combination of the inputs. -/
theorem bezout (E : Trace a b hab) :
    (a : ℤ) * outS E + (b : ℤ) * outT E = (output E : ℤ) :=
  sorry

/-- The terminal remainder vanishes: `r (λ + 1) = 0`, the source's stop condition. -/
theorem stop (E : Trace a b hab) : E.data.r (E.data.stepCount + 1) = 0 :=
  sorry

/-- Every iteration before the stop is performed at a positive divisor: `r (n + 1) ≠ 0` for
`n < λ`. -/
theorem minimal (E : Trace a b hab) {n : ℕ} (hn : n < E.data.stepCount) :
    E.data.r (n + 1) ≠ 0 :=
  sorry

/-- The canonical extended Euclidean trace on `a ≥ b ≥ 0`: the concrete remainder/quotient data
the concrete `EuclidSequenceData` of Theorem 4.1.1 together with the coefficient columns `s` and `t` read off the
computable register recursion `stepRegister`. Only the `Prop`-valued law fields are deferred;
the data `r`, `q`, `stepCount`, `s` and `t` are concrete. -/
def canonical (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) : Trace a b hab where
  data := ofNat a b hab hz
  s := extS a b
  t := extT a b
  s_zero := sorry
  s_one := sorry
  t_zero := sorry
  t_one := sorry
  s_step := sorry
  t_step := sorry

variable {a b : ℕ} {hab : b ≤ a}

/-- The canonical trace carries the concrete remainder sequence `ofNat a b hab hz`. -/
theorem toSeq_canonical (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    toSeq (canonical a b hab hz) = ofNat a b hab hz :=
  sorry

/-- The output `d = r λ` of the canonical trace is the last computed remainder. -/
theorem output_canonical (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    output (canonical a b hab hz) = remainder a b (stepCount a b hz) :=
  sorry

/-- The output coefficient `s = s λ` of the canonical trace is the `s`-register of the concrete
register recursion at iteration `stepCount`. -/
theorem outS_canonical (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    outS (canonical a b hab hz) = extS a b (stepCount a b hz) :=
  sorry

/-- The output coefficient `t = t λ` of the canonical trace is the `t`-register of the concrete
register recursion at iteration `stepCount`. -/
theorem outT_canonical (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    outT (canonical a b hab hz) = extT a b (stepCount a b hz) :=
  sorry

/-- The canonical algorithm outputs the gcd: `d = r λ = gcd(a, b)`. -/
theorem gcd_eq_canonical (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    output (canonical a b hab hz) = Nat.gcd a b :=
  sorry

/-- The canonical algorithm satisfies the Bézout identity: `a * s λ + b * t λ = d`. -/
theorem bezout_canonical (a b : ℕ) (hab : b ≤ a) [Decidable (b = 0)]
    (hz : ∃ n, remainder a b (n + 2) = 0) :
    (a : ℤ) * outS (canonical a b hab hz) + (b : ℤ) * outT (canonical a b hab hz)
      = (output (canonical a b hab hz) : ℤ) :=
  sorry

end ExtEuclidTrace

end EuclidSequence
