/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_10_1_MemoryBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Assumption_3_3_2_MemoryBound
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Remark 3.10.1: Shamir's factoring and the need to bound memory-cell sizes

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 89.






See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 89.


1. *The realism half*: restricting the sizes of the numbers stored in the cells — requiring every
   cell content to have bounded bit length (`Ch3.IsBoundedCellLength`) — rules out that unbounded
   behaviour (`Ch3.IsUnboundedCellLength`, the negation of the foundation's predicate), which is the
   source's conclusion that one must bound cell sizes "to keep our formal model realistic". This is
   the labeled clause `remark_3_10_1_unbounded_bits_polynomial_time_factoring (1)` and its reusable
   atomic companion `Ch3.not_unboundedCellLength_of_bounded_cells`.
2. *Shamir's permissive half, read as an order claim*: the regime Shamir's unrestricted-cell
   machine exploits is exactly the regime in which the cell contents are *not* polynomially bounded
   in the input size (`¬ Ch3.IsPolynomialMemoryBound n s`, Assumption 3.3.2); being outside that
   polynomial magnitude bound means some cell content has more than `n` bits, i.e. exceeds the
   factoring input's own magnitude. This — the arithmetic content behind "factor an integer of size
   `n` while the cells may hold numbers with exponentially many bits" — is the labeled clause
   `remark_3_10_1_unbounded_bits_polynomial_time_factoring_unbounded_regime (2)`.

The permissive and realism halves are stated as separate atomic declarations — a top-level `∧`
bundling them is deliberately avoided. The source's permissive sentence is an algorithm-specific
time claim about Shamir's own machine; with no owner for the factoring algorithm or its cost
function, it is *not* promoted into a live algorithm-independent assertion such as
`∃ f, Ch3.IsPolynomialTime f` or `∀ f, Ch3.IsPolynomialTime f` together with an unbounded memory
state, both of which are false as written. Only the genuinely expressible order relation between the
unbounded-cell regime and the polynomial-magnitude regime is formalized.

The chapter has no owner for the factoring *problem* itself nor for any intractability
lower bound, so the passage's negative sentence ("there is no known polynomial-time factoring
algorithm on any realistic machine") is recorded here as motivation and is deliberately not stated
as a declaration: asserting it would require an unprovable lower bound. What is formalized is the
bounded-cell realism conclusion together with the order relation between the unbounded-cell regime
and the polynomial memory-magnitude regime, over the chapter's own vocabulary: the RAM memory
`Machine.RAM.memory : ℕ → ℤ` and its unit-cost running time `Machine.RAM.unitCost`, the
polynomial-time predicate `Ch3.IsPolynomialTime`, the bit-length bound `Ch3.IsBoundedCellLength`
(`Ch3/Remark_3_10_1_MemoryBound.lean`), and the polynomial memory bound
`Ch3.IsPolynomialMemoryBound` (Assumption 3.3.2).

The `#check`s below record the canonical asymptotic/leakage vocabulary and the chapter's cost
surface that this remark invokes.
-/

open Filter Asymptotics

namespace Ch3

public section

/-- The source's *unbounded* memory-cell regime: a memory state `s : ℕ → ℤ` whose cell contents
admit no bit-length bound — for every candidate bound `bound`, `s` fails to have bounded cell length
in the sense of `Ch3.IsBoundedCellLength`. This is the negation of the foundation's realism
constraint and is the shape of Shamir's "numbers stored in the memory cells may have exponentially
many bits" setting. -/
def IsUnboundedCellLength (s : ℕ → ℤ) : Prop :=
  ∀ bound : ℕ, ¬ IsBoundedCellLength bound s

/-- The defining unfolding of `IsUnboundedCellLength`: a state has unbounded cell length exactly
when no bit-length bound constrains its contents. This is the normal form downstream statements
rewrite with. -/
theorem isUnboundedCellLength_iff (s : ℕ → ℤ) :
    IsUnboundedCellLength s ↔ ∀ bound : ℕ, ¬ IsBoundedCellLength bound s :=
  sorry

/-- The realism half, atomically: bounding the sizes of the numbers stored in the cells — requiring
every cell content to have bit length at most `bound` (`Ch3.IsBoundedCellLength`) — rules out the
unbounded-cell regime (`Ch3.IsUnboundedCellLength`). This is the source's conclusion that
restricting cell sizes keeps the formal RAM model realistic. -/
theorem not_unboundedCellLength_of_bounded_cells (bound : ℕ) (s : ℕ → ℤ)
    (hs : IsBoundedCellLength bound s) :
    ¬ IsUnboundedCellLength s :=
  sorry

/-- Remark 3.10.1 (1): the realism clause of Shamir's remark, atomically. Restricting the sizes of
the numbers stored in the memory cells — bounding every cell content's bit length by `bound`
(`Ch3.IsBoundedCellLength`) — excludes the unbounded-cell regime in which the cells may hold numbers
with exponentially many bits (`Ch3.IsUnboundedCellLength`); this is the source's conclusion that
bounding cell sizes is what keeps the formal RAM model realistic. -/
theorem remark_3_10_1_unbounded_bits_polynomial_time_factoring (bound : ℕ) (s : ℕ → ℤ)
    (hs : IsBoundedCellLength bound s) :
    ¬ IsUnboundedCellLength s :=
  sorry

/-- The arithmetic content of Shamir's permissive setting ("factor an integer ... where the numbers
stored in the memory cells may have exponentially many bits"): if the memory state `s` is *not*
polynomially bounded in magnitude at input size `n` (`¬ Ch3.IsPolynomialMemoryBound n s`, Assumption
3.3.2), then some cell content has bit length — the chapter's `len`, `Int.bitLength (s a)` — already
exceeding `n`. This is the expressible order relation between the unbounded-cell regime and the input
size, over the chapter's own size measure, and it is the reusable atomic companion of the labeled
clause `(2)`. -/
theorem not_isPolynomialMemoryBound_exists_bitLength_gt (n : ℕ) (s : ℕ → ℤ)
    (hs : ¬ IsPolynomialMemoryBound n s) :
    ∃ a : ℕ, n < Int.bitLength (s a) :=
  sorry

/-- Remark 3.10.1 (2): Shamir's permissive half of the remark, read as an order claim rather than as
an algorithm-independent time assertion. The source's unrestricted-cell regime is the regime whose
cell contents are not polynomially bounded in the input size (`¬ Ch3.IsPolynomialMemoryBound n s`,
Assumption 3.3.2); in that regime some cell content has bit length (`Int.bitLength (s a)`, the
chapter's `len`) exceeding `n`, the size of the integer being factored — the arithmetic content behind
"factor an integer in polynomial time ... but where the numbers stored in the memory cells may have
exponentially many bits". This is the labeled clause that the bounded-cell realism clause `(1)` rules
out. -/
theorem remark_3_10_1_unbounded_bits_polynomial_time_factoring_unbounded_regime (n : ℕ) (s : ℕ → ℤ)
    (hs : ¬ IsPolynomialMemoryBound n s) :
    ∃ a : ℕ, n < Int.bitLength (s a) :=
  not_isPolynomialMemoryBound_exists_bitLength_gt n s hs

end


/-- The historical Shamir statement counts arithmetic instructions while
leaving the intermediate cell widths unrestricted. -/
public theorem unrestricted_RAM_factoring :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d : ℕ, 0 < C ∧
      ∀ n : ℕ, 1 < n →
        ∃ fuel : ℕ, ∃ finalState : ANTLocal.IntRAM.State,
          fuel + 1 ≤ C * ANTLocal.IntRAM.bitLength n ^ d ∧
          ANTLocal.IntRAM.run program ⟨0, ANTLocal.IntRAM.inputMemory [n]⟩ fuel =
            some finalState ∧
          program.getD finalState.pc .halt = .halt ∧
          ANTLocal.IntRAM.outputMatches finalState.memory (n.primeFactorsList.map Int.ofNat) := by
  sorry

end Ch3

-- Remark 3.10.1: the passage invokes the chapter's polynomial-time running-time surface and the
-- big-O vocabulary under which running times are reported. The canonical owner of the `=O` estimate
-- is mathlib's `Asymptotics.IsBigO`, with explicit-constant form `Asymptotics.IsBigOWith`, and the
-- chapter's standing eventual-definedness/eventual-positivity hypotheses are owned by
-- `Ch3.Definition_3_2_1_Eventually`. The polynomial-time predicate `Ch3.IsPolynomialTime` and the
-- machine with its unit-cost surface `Machine.RAM`/`Machine.RAM.unitCost` are reused from
-- `Ch3.Remark_3_3_5` and `Ch3.Remark_3_3_1_RAM`; the factorization of an integer is mathlib's
-- `Nat.factorization`.
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
#check Asymptotics.EventuallyDefined
#check Asymptotics.EventuallyPositive
#check Ch3.IsPolynomialTime
#check Machine.RAM
#check Machine.RAM.unitCost
#check Nat.factorization
