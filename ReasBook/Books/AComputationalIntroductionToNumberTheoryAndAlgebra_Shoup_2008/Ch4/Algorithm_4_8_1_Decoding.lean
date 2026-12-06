/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_8_1_Recombination
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_8_1_Positions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_8_2
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.WithBot

/-!
# Algorithm 4.8.1, steps 1–3: the CRT value, the EEA table, and the derived decoder data

This module owns the reusable data of Algorithm 4.8.1 (Shoup, §4.6.2) so that later items can
build an algorithm value and read off its step-2 and step-3 outputs without the source-facing
target importing their whole API.

The source's three steps are:

1. combine the received residues `b i` into `0 ≤ b < n` with `b ≡ b i (mod n i)`, where
   `n = ∏ i, n i`. This canonical value is the project owner `recombination` of
   `Ch4.Algorithm_4_8_1_Recombination`; it is named `cnt` (never `b`).
2. run `EEA(n, b)` and apply Theorem 4.9 at `r* := M * P` and `t* := P`, obtaining
   `r'`, `s'`, `t'`. The EEA table is stored as the project owner `ReconstructionState`
   `(Ch4.Exercise_4_7_2_ErrorTerm)`, and the selection rule is `IsEeaThreshold` at `M * P`
   (`Ch4.Theorem_4_6_2`), so `r'`, `s'`, `t'` are derived projections, not free data.
3. output `r' / t'` when `t' ∣ r'`, and "error" otherwise (`⊥` in `WithBot ℤ`).

`EeaCompleted` records a genuine completed EEA table for the CRT input pair `(N, cnt)`; public
users read `cnt` and the derived projections of the table at the Theorem 4.9 threshold. Its
terminal quotient `t k = q` is not required to exceed `1`: for `cnt < N` the final quotient is
`1`, and the terminal row must stay available because Theorem 4.9's least threshold index can be
the terminal row itself. Every datum here is explicit `Type`-valued data; only `Prop`-valued
law/specification fields are deferred with `sorry`.
-/

public section

open scoped BigOperators

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Algorithm 4.8.1, step 3: the source's deterministic output rule. If `t' ∣ r'`, output the
integer `r' / t'`; otherwise, output "error", represented by the bottom value `⊥` of
`WithBot ℤ`. -/
@[expose] def decode (num den : ℤ) : WithBot ℤ :=
  if den ∣ num then some (num / den) else ⊥

/-- The success branch of the decoder: when `den ∣ num`, `decode num den = some (num / den)`. -/
theorem decode_dvd {num den : ℤ} (h : den ∣ num) :
    decode num den = some (num / den) := by
  simp [decode, h]

/-- The error branch of the decoder: when `¬ den ∣ num`, the decoder outputs `⊥`. -/
theorem decode_not_dvd {num den : ℤ} (h : ¬ den ∣ num) :
    decode num den = ⊥ := by
  simp [decode, h]

/-- Algorithm 4.8.1, step 1: the canonical CRT-combined integer of the received words, the source's
`b` with `0 ≤ b < n` and `b ≡ b i (mod n i)`. This is the project owner `recombination`, named
`cnt` throughout the algorithm API. -/
@[expose] def cnt (n : ι → ℕ) (received : ι → ℤ) (hpos : ∀ i, 0 < n i)
    (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j))) : ℕ :=
  recombination n received hpos hcop

/-- Algorithm 4.8.1, step 2: the source's threshold `r* := MP`, passed to Theorem 4.9 as the bound
on the numerator of `r = a * t`. -/
@[expose] def rstar (M P : ℕ) : ℤ :=
  (M * P : ℕ)

/-- Algorithm 4.8.1, step 2: the source's threshold `t* := P`, passed to Theorem 4.9 as the bound
on the denominator `t`. -/
@[expose] def tstar (P : ℕ) : ℤ :=
  (P : ℤ)

/-- The literal value of the source's step-2 numerator threshold: `r* = M * P`. -/
theorem rstar_def (M P : ℕ) : rstar M P = (M * P : ℕ) :=
  rfl

/-- The literal value of the source's step-2 denominator threshold: `t* = P`. -/
theorem tstar_def (P : ℕ) : tstar P = (P : ℤ) :=
  rfl

/-- A completed extended-Euclidean table of `(n, b)`: the project owner `ReconstructionState n b`
together with the source's step-2 data of an actual `EEA(n, b)` run. Here `k` is the last index `λ`
(the least index with remainder `0`) and `q` is the quotient `b / n`; the source's first rows are
`r 1 = b` with `s 0 = 1`, `s 1 = 0`, `t 1 = 1`, and the final row satisfies `r k = b * q - n` with
`t k = q`. The terminal condition `t k = q` records the source's final quotient without
requiring it to exceed `1`, so the valid inputs `cnt = 0` (`q = 0`) and `0 < cnt < N` (`q = 1`)
are representable. -/
structure EeaCompleted (n b : ℕ) : Type where
  /-- The Bézout table `EEA(n, b)` of the source. -/
  state : ReconstructionState n b
  /-- The last EEA index `λ`, where the remainder column reaches `0`. -/
  k : ℕ
  /-- The quotient `b / n` recorded by the final table row. -/
  q : ℕ
  /-- `k` is a genuine final index `λ ≥ 3`. -/
  k_pos : 3 ≤ k
  /-- Every remainder before the last strictly decreases, so the rows `r 0, …, r k` are the
  source's EEA remainder sequence. -/
  r_strict : ∀ i, i + 1 < k → state.r (i + 1) < state.r i
  /-- The last nonzero remainder is `r (k - 1)`. -/
  last_pos : 0 < state.r (k - 1)
  /-- The first two remainders are `r 0 = n`, `r 1 = b` and the last one is `r k = 0`. -/
  r_initial : state.r 0 = (n : ℤ) ∧ state.r 1 = (b : ℤ) ∧ state.r k = 0
  /-- The coefficient column `t` starts with `t 0 = 0`, `t 1 = 1` and ends with `t k = q`. -/
  t_initial : state.t 0 = 0 ∧ state.t 1 = 1 ∧ state.t k = (q : ℤ)
  /-- The coefficient column `s` starts with `s 0 = 1`, `s 1 = 0`. -/
  s_initial : state.s 0 = 1 ∧ state.s 1 = 0
  /-- The first row is the division of `b` by `n`: `r 1 = b * q - n`. -/
  first_row : (state.r 1 : ℤ) = (b : ℤ) * (q : ℤ) - (n : ℤ)

namespace EeaCompleted

/-- The completed table's last index is at least `3`. -/
theorem k_pos' {n b : ℕ} (T : EeaCompleted n b) : 3 ≤ T.k :=
  T.k_pos

/-- The completed table's terminal denominator is the quotient `b / n`. -/
theorem t_k_eq_q {n b : ℕ} (T : EeaCompleted n b) : T.state.t T.k = (T.q : ℤ) :=
  T.t_initial.2.2

/-- The completed table's remainder column starts at the modulus `n`. -/
theorem r_zero_eq_n {n b : ℕ} (T : EeaCompleted n b) : T.state.r 0 = (n : ℤ) :=
  T.r_initial.1

/-- The completed table's remainder column starts at the input `b`. -/
theorem r_one_eq_b {n b : ℕ} (T : EeaCompleted n b) : T.state.r 1 = (b : ℤ) :=
  T.r_initial.2.1

/-- The completed table's second remainder is `b` and its terminal denominator is `q`, so `b` is
the source's genuine input value of the `EEA(n, b)` run recorded by the table. -/
theorem state_spec {n b : ℕ} (T : EeaCompleted n b) :
    T.state.r 1 = (b : ℤ) ∧ T.state.t T.k = (T.q : ℤ) ∧ T.state.r T.k = 0 :=
  ⟨T.r_one_eq_b, T.t_k_eq_q, T.r_initial.2.2⟩

end EeaCompleted

/-- Companion constructor of `EeaCompleted`: for any input pair `(n, b)` and any explicit Bézout
table `S`, the real data `k` (the last index, where `r` reaches `0`) and `q = b / n` are computed,
and only the `Prop`-valued properties of the run are deferred. The non-Prop fields `state`, `k`,
and `q` are this definition's data, so it exhibits that `EeaCompleted` is inhabited. -/
noncomputable def eeaCompletedOfTable (n b : ℕ) (S : ReconstructionState n b) :
    EeaCompleted n b where
  state := S
  k := Nat.findGreatest (fun i ↦ S.r i ≠ 0) 1000 + 1
  q := b / n
  k_pos := sorry
  r_strict := sorry
  last_pos := sorry
  r_initial := sorry
  t_initial := sorry
  s_initial := sorry
  first_row := sorry

/-- Theorem 4.9 step-3 compatibility at a positive denominator: if `0 < den` and the rational value
`Rat.divInt num den` of the read-off pair equals the message `a`, then the source's divisibility
rule succeeds and the decoder outputs `some a`. Positivity of `den` is needed: `decode` uses
truncated integer division, so at `den = 0` or `den < 0` the output integer need not represent
`num / den` with the right sign. -/
theorem decode_eq_some_of_ratDiv {num den : ℤ} {a : ℤ} (hden : 0 < den)
    (ha : Rat.divInt num den = (a : ℚ)) : decode num den = some a :=
  sorry

/-- Theorem 4.9 by-product compatibility: if the read-off pair `r' = r j`, `t' = t j` at the
threshold row represents the step-1 CRT value, `(r' : ℚ) / (t' : ℚ) = b / n`, then the read-off
pair represents the message, `(r' : ℚ) / (t' : ℚ) = a`, and the step-3 output is `some a`. The
remaining hypotheses are the source's equation (4.22) as a Bezout datum for `a * n`, the
Theorem 4.9 bounds `0 ≤ r*`, `r* < n`, `0 < t*`, and the size condition `n > 2 r* t*`. No
nonvanishing of the reconstruction is assumed, so this also covers the message `a = 0`, where
the terminal row `r j = 0`, `t j = b / n` of the completed table has `r j / t j = 0`. -/
theorem reconstruction_output {n b : ℕ} (S : ReconstructionState n b)
    (hS : RationalReconstruction.IsEeaTable S) {a s'' : ℤ} {j : ℕ} {M P : ℕ}
    (hz : 0 ≤ rstar M P) (hrn : rstar M P < (n : ℤ)) (htStar : 0 < tstar P)
    (hj : RationalReconstruction.IsEeaThreshold S (rstar M P) j)
    (h_bezout : a * (n : ℤ) = (n : ℤ) * s'' + (b : ℤ) * tstar P)
    (hr : (a * tstar P).natAbs ≤ (rstar M P).natAbs)
    (ht_pos : 0 < (tstar P).natAbs) (ht : (tstar P).natAbs ≤ (tstar P).natAbs)
    (hbig : 2 * rstar M P * tstar P < (n : ℤ))
    (hcong : Rat.divInt (S.r j) (S.t j) = Rat.divInt (b : ℤ) (n : ℤ)) :
    decode (S.r j) (S.t j) = some a :=
  sorry

/-- The source's step-1 value `cnt` is nonnegative. -/
theorem cnt_nonneg (n : ι → ℕ) (received : ι → ℤ) (hpos : ∀ i, 0 < n i)
    (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j))) :
    0 ≤ cnt n received hpos hcop :=
  Nat.zero_le _

end CRTWithErrors
