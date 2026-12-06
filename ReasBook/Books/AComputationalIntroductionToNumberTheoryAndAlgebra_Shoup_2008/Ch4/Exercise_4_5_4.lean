/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_7_2_ErrorTerm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.SumTwoSquares

/-!
# Exercise 4.5.4 (source §4.5): the effective Fermat two-squares algorithm and its correctness

Source passage (Shoup, §4.5, closing paragraph):

> "Let us now put all the ingredients together to get an algorithm to find `r, t` such that
> `p = r² + t²`.
> 1. Find `β ∈ ℤ_p^*` such that `β² = -1`, using the above "trial and error" strategy.
> 2. Set `b ← rep(β)` (so that `β = [b]` and `b ∈ {0, …, p - 1}`).
> 3. Run the extended Euclidean algorithm on input `p, b` to obtain `EEA(p, b)`, and then apply
>    Theorem 4.7 with `n := p`, `b`, and `r* := t* := ⌊√p⌋ + 1`, to obtain the values `r` and `t`.
> 4. Output `r, t`."

> "When this algorithm terminates, we have `r² + t² = p`, as required: … since `r ≡ b·t (mod p)` and
> `b² ≡ -1 (mod p)`, it follows that `r² + t² ≡ 0 (mod p)`, and since `0 < r² + t² < 2p`, we must
> have `r² + t² = p`."

> "The (expected) running time of step 1 is `O(len(p)³)`. … Thus, the total (expected) running time
> is `O(len(p)³)`."

## Formalization map

The four prose steps become the stored data of the bundled owner `TwoSquaresAlgorithm` together
whose main labeled entry is the correctness theorem `Algorithm.algorithm_correct`, with atomic
companion lemmas for the argument:

1. The root `β` of `-1` is the field `root : ZMod p`, whose existence for `p % 4 ≠ 3` is the
   canonical `ZMod.exists_sq_eq_neg_one_iff`; the field `hp4` records the source's
   `p ≡ 1 (mod 4)` hypothesis in the `p % 4 ≠ 3` form used by that owner.
2. The representative `b = rep(β)` is the field `b : ℕ` together with the `Prop` field
   `rep_spec : (b : ZMod p) = root`, i.e. the canonical `ZMod.val` representative.
3. The table `EEA(p, b)` is the project owner `ReconstructionState p b`
   (`Ch4.Exercise_4_7_2_ErrorTerm`); the source's thresholds `r* := t* := ⌊√p⌋ + 1` are the fields
   `rStar`, `tStar` (with their defining equalities `rStar_def`, `tStar_def`), and the Theorem 4.7
   read-off index is the field `j` with its strict-crossing specification
   `j_spec : Int.CrossingIndex state rStar j` (`Ch4.Exercise_4_5_2_EEA`). The source's `r := r_j`
   and `t := t_j` are the projections `state.r j` and `state.t j`.
4. The output step is the correctness theorem `algorithm_correct : (state.r j)² + (state.t j)² = p`,
   with the sources' congruence and the strict bound `0 < r² + t² < 2p` exposed as companion
   lemmas. The congruence form `algorithm_correct_zmodEq`, the growth form
   `algorithm_correct_growth`, and the source-facing existential `exists_sq_add_sq` record the
   remaining textbook readings.

The Chapter-9 expected-running-time sentence is *not* formalized: the source explicitly defers the
notion of expected running time to Chapter 9, so there is no cost model available here.

The reusable mathematics stays owned by the existing component declarations
(`Int.exists_thue`, `Int.thueOptimum`, `Int.CrossingIndex`, `ReconstructionState`,
`ZMod.exists_sq_eq_neg_one_iff`, `Nat.Prime.sq_add_sq`); this item only bundles the source's
algorithm and states its correctness.

The file carries statements only: every proof body is `:= sorry`.
-/

public section

namespace Int

variable {p : ℕ}

/-- The source's §4.5 closing algorithm: find `r, t` with `p = r² + t²` for a prime
`p ≡ 1 (mod 4)`.

The owner stores the source's step-1 root `β` of `-1` (`root`), the source's step-1 hypothesis
`p ≡ 1 (mod 4)` (`hp4`, in the `p % 4 ≠ 3` form used by `ZMod.exists_sq_eq_neg_one_iff`), the
step-2 representative `b = rep(β)` (`b` with `rep_spec`), the step-3 table `EEA(p, b)`
(`state : ReconstructionState p b`), the step-3 thresholds `r* := t* := ⌊√p⌋ + 1`
(`rStar`, `tStar` with `rStar_def`, `tStar_def`), and the Theorem 4.7 read-off index `j` with its
strict-crossing specification `j_spec : Int.CrossingIndex state rStar j`. The source's step-3
values `r := r_j` and `t := t_j` are the projections `state.r j` and `state.t j`. The `Prop` fields
`rep_spec`, `root_sq`, and `j_spec` are proof debt; the data fields are explicit. -/
structure TwoSquaresAlgorithm (p : ℕ) [Fact p.Prime] where
  /-- The source's hypothesis `p ≡ 1 (mod 4)`, in the `p % 4 ≠ 3` form of
  `ZMod.exists_sq_eq_neg_one_iff`. -/
  hp4 : p % 4 ≠ 3
  /-- The source's step-1 root `β ∈ ℤ_p^*` with `β² = -1`. -/
  root : ZMod p
  /-- The source's step-2 representative `b = rep(β) ∈ {0, …, p - 1}`. -/
  b : ℕ
  /-- The source's step-2 range condition `b ∈ {0, …, p - 1}`. -/
  hb_lt : b < p
  /-- The source's step-2 condition `β = [b]`, i.e. `b` is the canonical representative
  `ZMod.val` of `root`. -/
  rep_spec : (b : ZMod p) = root
  /-- The source's step-1 defining property `β² = -1` of the root `β`. -/
  root_sq : root ^ 2 = -1
  /-- The source's step-3 table `EEA(p, b)`. -/
  state : ReconstructionState p b
  state_is_trace : state.IsSourceTrace
  /-- The source's step-3 threshold `r*`. -/
  rStar : ℤ
  /-- The source's step-3 threshold `t*`. -/
  tStar : ℤ
  /-- The source's step-3 definition `r* := ⌊√p⌋ + 1`. -/
  rStar_def : rStar = (Nat.sqrt p : ℤ) + 1
  /-- The source's step-3 definition `t* := ⌊√p⌋ + 1`. -/
  tStar_def : tStar = (Nat.sqrt p : ℤ) + 1
  /-- The source's step-3 read-off index: the first remainder of `EEA(p, b)` that falls below
  `r*`. -/
  j : ℕ
  /-- The source's step-3 specification of `j`: the strict-crossing condition
  `Int.CrossingIndex state rStar j` of Theorem 4.7. -/
  j_spec : CrossingIndex state rStar j

variable {p : ℕ} [Fact p.Prime] {A : TwoSquaresAlgorithm p}

/-- The step-2 range condition `b ∈ {0, …, p - 1}`: the stored representative satisfies `b < p`. -/
theorem TwoSquaresAlgorithm.b_lt (A : TwoSquaresAlgorithm p) :
    A.b < p :=
  sorry

/-- `b ≡ β (mod p)` in integer form: the stored representative `b` and the root `β` have the same
residue in `ZMod p`. -/
theorem TwoSquaresAlgorithm.rep_zmod (A : TwoSquaresAlgorithm p) :
    (A.b : ZMod p) = A.root :=
  sorry

/-- The source's `b² ≡ -1 (mod p)`: the root relation `β² = -1` gives `[b]² = -1` for the stored
representative `b`. -/
theorem TwoSquaresAlgorithm.b_sq (A : TwoSquaresAlgorithm p) :
    (A.b : ZMod p) ^ 2 = -1 :=
  sorry

/-- The source's `r ≡ b · t (mod p)` for the read-off values `r := state.r j` and
`t := state.t j`. This is `Int.effectiveThue_selection_congruence` at the algorithm's stored
crossing index. -/
theorem TwoSquaresAlgorithm.congruence (A : TwoSquaresAlgorithm p) :
    A.state.r A.j ≡ (A.b : ℤ) * A.state.t A.j [ZMOD (p : ℤ)] :=
  sorry

/-- Divisibility form `(p : ℤ) ∣ r - b · t` of the source congruence `r ≡ b · t (mod p)`. -/
theorem TwoSquaresAlgorithm.congruence_eq (A : TwoSquaresAlgorithm p) :
    (p : ℤ) ∣ A.state.r A.j - (A.b : ℤ) * A.state.t A.j :=
  sorry

/-- `0 ≤ r < r*` for the read-off value `r := state.r j`, the Theorem 4.7 bound on `r`. -/
theorem TwoSquaresAlgorithm.resultant_bound (A : TwoSquaresAlgorithm p) :
    0 ≤ A.state.r A.j ∧ A.state.r A.j < A.rStar :=
  sorry

/-- `0 < |t| < t*` for the read-off value `t := state.t j`, the Theorem 4.7 bound on `t`. -/
theorem TwoSquaresAlgorithm.t_bound (A : TwoSquaresAlgorithm p) :
    0 < (A.state.t A.j).natAbs ∧ (A.state.t A.j).natAbs < A.tStar.natAbs :=
  sorry

/-- The source's `r² + t² ≡ 0 (mod p)`: `r ≡ b · t (mod p)` together with `b² ≡ -1 (mod p)`
annihilates the sum of squares modulo `p`. -/
theorem TwoSquaresAlgorithm.algorithm_correct_zmodEq (A : TwoSquaresAlgorithm p) :
    ((A.state.r A.j) ^ 2 + (A.state.t A.j) ^ 2 : ℤ) ≡ 0 [ZMOD (p : ℤ)] :=
  sorry

/-- The source's strict growth bound `0 < r² + t² < 2p` for the read-off values. The lower bound
comes from `0 < |t|`; the upper bound from `0 ≤ r < r*` and `0 < |t| < t*` with
`r* = t* = ⌊√p⌋ + 1`, so that the integer values are at most floor(sqrt p) in magnitude and their squares sum to less than 2p. -/
theorem TwoSquaresAlgorithm.algorithm_correct_growth (A : TwoSquaresAlgorithm p) :
    0 < (A.state.r A.j) ^ 2 + (A.state.t A.j) ^ 2 ∧
      (A.state.r A.j) ^ 2 + (A.state.t A.j) ^ 2 < 2 * (p : ℤ) :=
  sorry

/-- Exercise 4.5.4: correctness of the source's effective Fermat two-squares algorithm. When the
procedure terminates, the read-off values `r := state.r j` and `t := state.t j` satisfy
`r² + t² = p`, the source's required output. The source's argument combines
`algorithm_correct_zmodEq` (`r² + t² ≡ 0 (mod p)`) with `algorithm_correct_growth`
(`0 < r² + t² < 2p`). -/
theorem TwoSquaresAlgorithm.algorithm_correct (A : TwoSquaresAlgorithm p) :
    (A.state.r A.j) ^ 2 + (A.state.t A.j) ^ 2 = p :=
  sorry

/-- Existential output form of the algorithm: the read-off values yield a representation of the
prime `p` as a sum of two squares, `∃ a b : ℕ, a² + b² = p`, compatible with the canonical
existence owner `Nat.Prime.sq_add_sq`. -/
theorem TwoSquaresAlgorithm.exists_sq_add_sq (A : TwoSquaresAlgorithm p) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  sorry

/-- An explicit construction of a `TwoSquaresAlgorithm` from the concrete data of the source's
four steps: the root `β` of `-1`, its canonical representative `b = ZMod.val root` (the source's
step 2 `b ← rep(β)`, with `b < p` and `[b] = β` derived from the range of `ZMod.val`), the EEA
table on `(p, b)`, and a read-off index `j` crossing the threshold `⌊√p⌋ + 1`. The thresholds are
fixed to the source's `r* := t* := ⌊√p⌋ + 1`. No instance is declared or registered for the
structure; this `def` is the visible constructor returning real data. -/
def mkTwoSquaresAlgorithm (p : ℕ) [Fact p.Prime] (hp4 : p % 4 ≠ 3) (root : ZMod p)
    (hroot : root ^ 2 = -1) (state : ReconstructionState p (ZMod.val root))
    (hstate : state.IsSourceTrace) (j : ℕ)
    (hj : CrossingIndex state ((Nat.sqrt p : ℤ) + 1) j) : TwoSquaresAlgorithm p where
  hp4 := hp4
  root := root
  b := ZMod.val root
  hb_lt := ZMod.val_lt root
  rep_spec := ZMod.natCast_zmod_val root
  root_sq := hroot
  state := state
  state_is_trace := hstate
  rStar := (Nat.sqrt p : ℤ) + 1
  tStar := (Nat.sqrt p : ℤ) + 1
  rStar_def := rfl
  tStar_def := rfl
  j := j
  j_spec := hj

end Int

-- Canonical anchors for this item: the Theorem 4.7 conclusion is owned by `Int.exists_thue`, the
-- EEA-table selection rule by `Int.CrossingIndex`, the table by `ReconstructionState`, the
-- root of `-1` by `ZMod.exists_sq_eq_neg_one_iff`, and the two-squares existence theorem by
-- `Nat.Prime.sq_add_sq`; `ZMod.val` is the source's `rep`.
#check @Int.exists_thue
#check @Int.CrossingIndex
#check @ReconstructionState
#check @ZMod.exists_sq_eq_neg_one_iff
#check @Nat.Prime.sq_add_sq
#check @ZMod.val
#check @Int.TwoSquaresAlgorithm
#check @Int.TwoSquaresAlgorithm.algorithm_correct
#check @Int.mkTwoSquaresAlgorithm

end
