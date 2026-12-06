/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_6_2

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_8_1_Decoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_8_2
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Finset.Card

/-!
# Algorithm 4.8.1 (source §4.6.2): Bob's decoder for Chinese remaindering with errors

Source (Shoup, §4.6.2, "Application: Chinese remaindering with errors"). Alice encodes an
integer `a`, with `0 ≤ a ≤ M`, as the residue sequence `a i = a mod n i` over a pairwise-coprime
family `n 1, …, n k` with product `n = n 1 ⋯ n k`; Bob receives a corrupted encoding
`b 1, …, b k`. With `G` and `B` the good and bad position sets (`|B| ≤ l`), `M` the bound
`0 ≤ a ≤ M`, and `P` an upper bound on the product of any `l` of the moduli, the source assumes
`n > 2 * M * P ^ 2` and describes
Bob's recovery procedure:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 114.





See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 114.


Formalization map. Step 1 is the canonical CRT value `CRTWithErrors.cnt = recombination n received`,
whose congruence and range are `cnt_congruent` and
`cnt_lt_prod`, shared with `recombination_lt_prod`. Step 2 is the stored, genuine EEA table
`state : ReconstructionState (∏ i, n i) cnt`:
the source's `EEA(n, b)` run on the CRT input pair. Theorem 4.9's selection rule is
`IsEeaThreshold state (M * P) threshold`, and the by-products `r'`, `s'`, `t'` are the derived
projections `num := state.r threshold`, the `byProducts` second component, and
`den := state.t threshold`. Step 3 is `decode num den`, i.e. `some (num / den)` when `den ∣ num`
and `⊥` otherwise.

The algorithm owner `CRTWithErrorsAlgorithm` therefore stores only the source's inputs and the
step-2 table; `num`, `s'`, `den` and `output` are deterministic derived data, so no free
numerator, denominator or output field can disagree with the procedure. The good/bad position
data `G`, `B` is the project owner `GoodBadPositions`. Proof bodies are `:= sorry`; every datum
is explicit `Type`-valued data.
-/

public section

open scoped BigOperators

namespace CRTWithErrors

open GoodBadPositions

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Algorithm 4.8.1 (1): Bob's decoder for Chinese remaindering with errors and its concrete data.

The pairwise-coprime positive moduli `n i`, the bounds `M`, `l`, `P`, the received encoding, the
source's good/bad position pair `G`, `B`, and the step-2 completed table
`eea : EeaCompleted (∏ i, n i) cnt` of the source's `EEA(n, cnt)` run for the step-1 CRT value
`cnt`. The step-2 selection `j` is Theorem 4.9's smallest genuine EEA index with `r j ≤ M * P`,
and the step-2 and step-3 data `num`, `s'`, `den`, `output` are derived from `eea.state` and
`j`. -/
structure CRTWithErrorsAlgorithm (ι : Type u) [Fintype ι] [DecidableEq ι] where
  /-- The moduli `n 1, …, n k` of the source's pairwise relatively prime family. -/
  n : ι → ℕ
  /-- The source's hypothesis that the moduli are positive. -/
  n_pos : ∀ i, 0 < n i
  /-- The source's hypothesis that the moduli are relatively prime in pairs. -/
  n_coprime : Pairwise (fun i j ↦ (n i).Coprime (n j))
  /-- The source's bound `0 ≤ a ≤ M` on the encoded message `a`. -/
  M : ℕ
  /-- The source's bound `l` on the number of corrupted coordinates. -/
  l : ℕ
  /-- The source's upper bound `P` on the product of any `l` of the moduli `n i`. -/
  P : ℕ
  /-- The corrupted encoding `b 1, …, b k` received by Bob. -/
  received : ι → ℤ
  /-- The source's good/bad position pair `(G, B)` of the encodings. -/
  positions : GoodBadPositions ι
  /-- The source's step-2 completed table `EEA(N, cnt)` of the step-1 value `cnt = recombination n
  received` and the modulus product `N = ∏ i, n i`. The owner `EeaCompleted` ties the stored
  Bézout table to an actual `EEA(N, cnt)` run: its remainder column starts `r 0 = N`, `r 1 = cnt`,
  and its terminal denominator is `t k = q = cnt / N`, without requiring `q > 1`. -/
  eea : EeaCompleted (∏ i, n i) (recombination n received n_pos n_coprime)
  /-- The source table `EEA(n, cnt)` is a genuine extended-Euclidean table; this is the
  Theorem 4.9 side condition `IsEeaTable`, carried as proof-only data. -/
  isEeaTable : RationalReconstruction.IsEeaTable eea.state
  /-- Theorem 4.9's selection: the threshold index `j` and the rule that `j` is the smallest
  genuine EEA index with `r j ≤ M * P`. -/
  j : ℕ
  /-- The source's step-2 index selection rule at `r* := M * P`. -/
  isThreshold : RationalReconstruction.IsEeaThreshold eea.state (rstar M P) j

namespace CRTWithErrorsAlgorithm

/-- Algorithm 4.8.1 (2), step 1: the CRT-combined integer `b` of the received residues. -/
abbrev cnt (alg : CRTWithErrorsAlgorithm ι) : ℕ :=
  CRTWithErrors.cnt alg.n alg.received alg.n_pos alg.n_coprime

/-- Algorithm 4.8.1: step 1, the CRT-combined value `b := cnt alg` is congruent to each received
residue `b i` modulo `n i`, i.e. `b ≡ b i (mod n i)`. -/
theorem cnt_congruent (alg : CRTWithErrorsAlgorithm ι) (i : ι) :
    (cnt alg : ℤ) ≡ alg.received i [ZMOD (alg.n i : ℤ)] :=
  CRTWithErrors.recombination_congruent alg.n alg.received alg.n_pos alg.n_coprime i

/-- Algorithm 4.8.1: step 1, the CRT-combined value satisfies the source's range condition
`0 ≤ b < n`, with `n = ∏ i, n i`. -/
theorem cnt_lt_prod (alg : CRTWithErrorsAlgorithm ι) : cnt alg < ∏ i, alg.n i :=
  sorry

/-- The stored step-2 completed table `EEA(N, cnt)` of the CRT input pair. -/
abbrev state (alg : CRTWithErrorsAlgorithm ι) :
    ReconstructionState (∏ i, alg.n i) (cnt alg) :=
  alg.eea.state

/-- The completed table's remainder column starts at the modulus product `N`. -/
theorem state_r_zero (alg : CRTWithErrorsAlgorithm ι) :
    (state alg).r 0 = ((∏ i, alg.n i : ℕ) : ℤ) :=
  alg.eea.r_zero_eq_n

/-- The completed table's second remainder is the step-1 CRT value `cnt`. -/
theorem state_r_one (alg : CRTWithErrorsAlgorithm ι) :
    (state alg).r 1 = (cnt alg : ℤ) :=
  alg.eea.r_one_eq_b

/-- The stored table is the `EEA` run of the CRT input pair: its remainder column starts with
`N` and `cnt`, and its terminal denominator is the quotient `cnt / N`. -/
theorem state_spec (alg : CRTWithErrorsAlgorithm ι) :
    (state alg).r 1 = (cnt alg : ℤ) ∧ (state alg).t alg.eea.k = (alg.eea.q : ℤ) ∧
      (state alg).r alg.eea.k = 0 :=
  alg.eea.state_spec

/-- Algorithm 4.8.1 (3), step 2: the table is the one completed by the source's `EEA` run. -/
theorem state_eq (alg : CRTWithErrorsAlgorithm ι) : state alg = alg.eea.state :=
  sorry

/-- Algorithm 4.8.1 (4), step 2: the source's numerator threshold `r* := MP`. -/
abbrev rstar (alg : CRTWithErrorsAlgorithm ι) : ℤ :=
  CRTWithErrors.rstar alg.M alg.P

/-- Algorithm 4.8.1 (5), step 2: the source's denominator threshold `t* := P`. -/
abbrev tstar (alg : CRTWithErrorsAlgorithm ι) : ℤ :=
  CRTWithErrors.tstar alg.P

/-- Algorithm 4.8.1 (7), step 2: the rational-reconstruction numerator `r' = r j` read off
from the table `EEA(n, b)` at the threshold index. -/
@[expose] def num (alg : CRTWithErrorsAlgorithm ι) : ℤ :=
  alg.state.r alg.j

/-- Algorithm 4.8.1 (8), step 2: the rational-reconstruction coefficient `s' = s j` read off
from the table at the threshold index. -/
@[expose] def s' (alg : CRTWithErrorsAlgorithm ι) : ℤ :=
  alg.state.s alg.j

/-- Algorithm 4.8.1 (9), step 2: the rational-reconstruction denominator `t' = t j` read off
from the table at the threshold index. -/
@[expose] def den (alg : CRTWithErrorsAlgorithm ι) : ℤ :=
  alg.state.t alg.j

/-- Algorithm 4.8.1 (10), step 2: the concrete by-product triple `(r', s', t')` read off at the
threshold index, as the project owner `RationalReconstruction.byProducts` applied to the stored
table `EEA(n, b)` and the selected index `j`. -/
abbrev byProducts (alg : CRTWithErrorsAlgorithm ι) : ℤ × ℤ × ℤ :=
  RationalReconstruction.byProducts (state alg) alg.j

/-- Algorithm 4.8.1 (11), step 3: the source's output, `some (r' / t')` when `t' ∣ r'` and `⊥`
("error") otherwise. -/
@[expose] def output (alg : CRTWithErrorsAlgorithm ι) : WithBot ℤ :=
  decode alg.num alg.den

/-- Algorithm 4.8.1, step 2: the stored selection is Theorem 4.9's threshold rule at
`r* = M * P`. -/
theorem threshold_spec (alg : CRTWithErrorsAlgorithm ι) :
    RationalReconstruction.IsEeaThreshold alg.state (rstar alg) alg.j :=
  alg.isThreshold

/-- The stored table is a genuine extended-Euclidean table, the `IsEeaTable` side condition of
Theorem 4.9. -/
theorem state_isEeaTable (alg : CRTWithErrorsAlgorithm ι) :
    RationalReconstruction.IsEeaTable (state alg) :=
  sorry

/-- Algorithm 4.8.1 (12), step 2: the by-product triple `(r', s', t')` is the `r`, `s`, `t`
entries of the stored table at the threshold index `j`. -/
theorem byProducts_spec (alg : CRTWithErrorsAlgorithm ι) :
    alg.byProducts = (alg.num, alg.s', alg.den) :=
  sorry

/-- Algorithm 4.8.1 (13), step 3: the output is definitionally the source's divisibility rule on the
derived numerator and denominator. -/
theorem output_eq_decode (alg : CRTWithErrorsAlgorithm ι) :
    output alg = decode (num alg) (den alg) :=
  sorry

/-- Algorithm 4.8.1 (14), step 3: when the divisibility test `t' ∣ r'` succeeds, the decoder
outputs the integer `r'/t'`. -/
theorem output_of_dvd (alg : CRTWithErrorsAlgorithm ι) (h : den alg ∣ num alg) :
    output alg = some (num alg / den alg) :=
  sorry

/-- Algorithm 4.8.1 (15), step 3: when the divisibility test `t' ∣ r'` fails, the decoder outputs
"error", i.e. `⊥`. -/
theorem output_of_not_dvd (alg : CRTWithErrorsAlgorithm ι) (h : ¬ den alg ∣ num alg) :
    output alg = ⊥ :=
  sorry

/-- Step 2 of Algorithm 4.8.1: the numerator `r' = r j` read off at the threshold index is the
Theorem 4.9 by-product `r` in the selected row `j` of the stored table. -/
theorem num_spec (alg : CRTWithErrorsAlgorithm ι) : num alg = (state alg).r alg.j :=
  sorry

/-- Step 2 of Algorithm 4.8.1: the coefficient `s' = s j` read off at the threshold index is the
Theorem 4.9 by-product `s` in the selected row `j` of the stored table. -/
theorem s'_spec (alg : CRTWithErrorsAlgorithm ι) : alg.s' = (state alg).s alg.j :=
  sorry

/-- Step 2 of Algorithm 4.8.1: the denominator `t' = t j` read off at the threshold index is the
Theorem 4.9 by-product `t` in the selected row `j` of the stored table. -/
theorem den_spec (alg : CRTWithErrorsAlgorithm ι) : den alg = (state alg).t alg.j :=
  sorry

end CRTWithErrorsAlgorithm

namespace CRTWithErrorsAlgorithm

/-- The bounded-corruption hypotheses determine the decoded integer. -/
theorem decode_correct {ι : Type u} [Fintype ι] [DecidableEq ι]
    (alg : CRTWithErrorsAlgorithm ι) {a : ℤ}
    (ha_nonneg : 0 ≤ a) (ha_le : a ≤ alg.M)
    (hbad : alg.positions.IsWithinBadBound alg.l)
    (hP : IsProductBound alg.n alg.l alg.P)
    (hn : 2 * alg.M * alg.P ^ 2 < ∏ i, alg.n i)
    (hpos_link : ∀ i, i ∈ alg.positions.good ↔ alg.received i = a % (alg.n i : ℤ)) :
    alg.output = some a :=
  sorry

/-- The same conclusion with an explicitly supplied Bézout witness. -/
theorem decode_correct_of_bezout {ι : Type u} [Fintype ι] [DecidableEq ι]
    (alg : CRTWithErrorsAlgorithm ι) {a s : ℤ}
    (ha_nonneg : 0 ≤ a) (ha_le : a ≤ alg.M)
    (hbad : alg.positions.IsWithinBadBound alg.l)
    (hP : IsProductBound alg.n alg.l alg.P)
    (hn : 2 * alg.M * alg.P ^ 2 < ∏ i, alg.n i)
    (hpos_link : ∀ i, i ∈ alg.positions.good ↔ alg.received i = a % (alg.n i : ℤ))
    (hbez : a * (∏ i ∈ alg.positions.bad, alg.n i : ℤ) =
      (∏ i, alg.n i : ℤ) * s + (cnt alg : ℤ) * den alg) :
    alg.output = some a :=
  sorry

end CRTWithErrorsAlgorithm

-- Canonical anchors underlying the source's construction: the indexed Chinese remainder map
-- (step 1) with its bound and the item-local recombination owner, the EEA table with the
-- Theorem 4.9 threshold selection (step 2), and the rational output rule (step 3).
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check CRTWithErrors.cnt
#check CRTWithErrors.recombination_congruent
#check CRTWithErrors.recombination_lt_prod
#check RationalReconstruction.IsEeaThreshold
#check Rat.divInt

end CRTWithErrors


@[expose] public section

namespace ANT.Ch4

open ANTLocal

/-- The source decoder uses one CRT reconstruction and one EEA threshold. -/
def sourceCRTDecode {k : ℕ} (moduli received : Fin k → ℕ) (M P : ℕ) : Option ℤ :=
  let n : ℕ := ∏ i, moduli i
  let b := CRT.sourceReconstruct moduli received
  let row := Euclid.row n b (RationalReconstruction.sourceReconstructionIndex n b (M * P))
  if row.t ≠ 0 ∧ row.t ∣ (row.r : ℤ) then some ((row.r : ℤ) / row.t) else none

theorem sourceCRTDecode_correct {k : ℕ} (moduli received : Fin k → ℕ) (M P ell a : ℕ)
    (hMod : ∀ i, 0 < moduli i)
    (hCop : Pairwise (fun i j ↦ Nat.Coprime (moduli i) (moduli j)))
    (ha : a ≤ M)
    (hBad : (Finset.univ.filter (fun i ↦ received i ≠ a % moduli i)).card ≤ ell)
    (hP : CRTWithErrors.IsProductBound moduli ell P) (hSize : 2 * M * P ^ 2 < ∏ i, moduli i) :
    sourceCRTDecode moduli received M P = some (a : ℤ) := by
  sorry

end ANT.Ch4
