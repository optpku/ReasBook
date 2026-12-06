/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_7_2_ErrorTerm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_6_2
public import Mathlib.Data.Rat.Defs

/-!
# Bob's rational-reconstruction data (Algorithm 4.7.2)

The reusable, source-facing owner `RationalReconstruction.RationalRecoveryAlgorithm` of Algorithm
4.7.2 (Shoup, §4.6.1): Bob's upper bound `M` on the denominator of `z = s / t`, his digit count
`k`, the integer `b` formed from the `k` high-order digits, the extended-Euclid table `EEA(n, b)`
on `n = 10 ^ k`, and the Theorem 4.9 selection index `j`.

Following Theorem 4.6.2, the selected by-products `r' = r j`, `s' = s j`, `t' = t j` are read off
from the table at `j` (the triple `byProducts state j`), the step-3 output is
`value = -s' / t'`, and the source's selection rule `r* := t* := M` is the separate
`Prop`-valued certificate `IsEeaThreshold state (M : ℤ) j`. Only this certificate (and the
computation-supplied index `j`) is deferred with `sorry`; every datum `M`, `k`, `b`, `state`, `j`
is explicit on the data side.
-/

public section

namespace RationalReconstruction

/-- Algorithm 4.7.2: Bob's carried computation data for recovering `z = s / t` from `k` high-order
decimal digits and an upper bound `M` on `t`. The integer `b` is the value formed from the
received digits and `state` is the extended-Euclid table `EEA(10 ^ k, b)`; `j` is the index at
which Theorem 4.9 is applied with `r* := t* := M`. The selection certificate is not stored, since
it is a `Prop`-valued hypothesis of the correctness statement rather than source computation
data. -/
structure RationalRecoveryAlgorithm where
  /-- The source's upper bound `M` on the denominator `t` of `z = s / t`. -/
  M : ℕ
  /-- The source's number `k` of high-order digits given to Bob, with `n = 10 ^ k`. -/
  k : ℕ
  /-- The source's step-1 integer `b = Σ_{i = 1}^{k} zᵢ 10 ^ (k - i)`. -/
  b : ℕ
  /-- The source's step-2 table `EEA(n, b)` with `n = 10 ^ k`. -/
  state : ReconstructionState (10 ^ k) b
  /-- The Theorem 4.9 by-product index selected with `r* := t* := M`. -/
  j : ℕ

/-- The visible constructor of `RationalRecoveryAlgorithm` from Bob's computation data. No
instance is declared or registered for the structure. -/
def mkAlgorithm (M k b : ℕ) (state : ReconstructionState (10 ^ k) b) (j : ℕ) :
    RationalRecoveryAlgorithm where
  M := M
  k := k
  b := b
  state := state
  j := j

/-- The source's step-1 scale `n = 10 ^ k`. -/
def RationalRecoveryAlgorithm.n (R : RationalRecoveryAlgorithm) : ℕ :=
  10 ^ R.k

/-- The source's `s' := s j` read off at the Theorem 4.9 index `j` (without the sign). -/
def RationalRecoveryAlgorithm.s' (R : RationalRecoveryAlgorithm) : ℤ :=
  R.state.s R.j

/-- The source's `t' := t j` read off at the Theorem 4.9 index `j`. -/
def RationalRecoveryAlgorithm.t' (R : RationalRecoveryAlgorithm) : ℤ :=
  R.state.t R.j

/-- The source's step-2 by-products `(r', s', t')`, the triple `byProducts state j`. -/
def RationalRecoveryAlgorithm.byProducts (R : RationalRecoveryAlgorithm) : ℤ × ℤ × ℤ :=
  RationalReconstruction.byProducts R.state R.j

/-- The source's step-3 output `-s' / t' = -s j / t j`: the project's `convergent` at `j`. -/
def RationalRecoveryAlgorithm.value (R : RationalRecoveryAlgorithm) : ℚ :=
  Rat.divInt (-(R.s')) R.t'

/-- Characterizing property of the projection `n`: Bob's scale is `10 ^ k`. -/
theorem RationalRecoveryAlgorithm.n_def (R : RationalRecoveryAlgorithm) :
    R.n = 10 ^ R.k :=
  sorry

/-- Specification of the projection `byProducts`: Bob's triple is `(r j, s j, t j)`. -/
theorem RationalRecoveryAlgorithm.byProducts_spec (R : RationalRecoveryAlgorithm) :
    R.byProducts = (R.state.r R.j, R.s', R.t') :=
  sorry

/-- Specification of the output: Bob's `value` is `-s' / t'`, which is exactly the project's
`convergent state j` of `Ch4.Exercise_4_7_2_ErrorTerm`. -/
theorem RationalRecoveryAlgorithm.value_eq_convergent (R : RationalRecoveryAlgorithm) :
    R.value = convergent R.state R.j :=
  sorry

/-- Specification of the output in terms of the read-off by-products. -/
theorem RationalRecoveryAlgorithm.value_spec (R : RationalRecoveryAlgorithm) :
    R.value = Rat.divInt (-(R.state.s R.j)) (R.state.t R.j) :=
  sorry

/-- The source's selection rule `r* := t* := M` at `j`: `j` is a genuine EEA index. -/
theorem RationalRecoveryAlgorithm.threshold_index (R : RationalRecoveryAlgorithm)
    (hthreshold : IsEeaThreshold R.state (R.M : ℤ) R.j) :
    IsEeaIndex R.state R.j :=
  sorry

/-- The source's selection rule `r* := t* := M` at `j`: the remainder bound `r j ≤ M`. -/
theorem RationalRecoveryAlgorithm.threshold_remainder_le (R : RationalRecoveryAlgorithm)
    (hthreshold : IsEeaThreshold R.state (R.M : ℤ) R.j) :
    R.state.r R.j ≤ (R.M : ℤ) :=
  sorry

/-- The source's selection rule `r* := t* := M` at `j`: minimality of `j` among genuine EEA
indices whose remainder satisfies `r m ≤ M`. -/
theorem RationalRecoveryAlgorithm.threshold_le (R : RationalRecoveryAlgorithm)
    (hthreshold : IsEeaThreshold R.state (R.M : ℤ) R.j) :
    ∀ m, IsEeaIndex R.state m → R.state.r m ≤ (R.M : ℤ) → R.j ≤ m :=
  sorry

/-- The by-product denominator bound supplied by Theorem 4.9 with `r* := t* := M`: for a source
fraction `s / t` with `0 < t ≤ M` and `10 ^ k > 2 * M ^ 2`, scaled by the non-zero integer `q`
from the reconstruction, the read-off by-products satisfy `s = s' q` and `t = t' q` and the
denominator `t' = t j` has `0 < |t'| ≤ M`. -/
theorem RationalRecoveryAlgorithm.t'_bound (R : RationalRecoveryAlgorithm) {s t : ℤ} {q : ℤ}
    (hthreshold : IsEeaThreshold R.state (R.M : ℤ) R.j)
    (hqr : s = R.state.s R.j * q) (hqt : t = R.state.t R.j * q)
    (ht_pos : 0 < t.natAbs) (htM : t.natAbs ≤ R.M)
    (hMn : R.M < 10 ^ R.k) (hbig : 2 * R.M ^ 2 < 10 ^ R.k) :
    0 < R.t'.natAbs ∧ R.t'.natAbs ≤ R.M :=
  sorry

end RationalReconstruction

end
