/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Data.List.OfFn

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_8_4_Cost

open Filter Asymptotics
open scoped Topology

/-!
# Remark 4.8.4 (source §4.6.2): the encoding and decoding procedures of Chinese remaindering
with errors both run in time `O(len(n)^2)`

Shoup §4.6.2 closes the description of the scheme of Definition 4.8.1 / Algorithm 4.8.1 — Alice
encoding a value `a` with `0 ≤ a < n := ∏ᵢ nᵢ` as the residue tuple `(a mod nᵢ)`, and Bob decoding a
received tuple by the three-step procedure of Algorithm 4.8.1 — with:

> "One easily checks that both the procedures to encode and decode a value `a` run in time
> `O(len(n)^2)`."

This file is the thin source-facing entry for that remark: the labeled bridge
`costs_encode_decode_bigO` states, for a concrete cost carrier over the CRT moduli `nᵢ`, that both
the encode and the decode run times are big-`O` of `len(n)^2`, with the source's `len` read as
`Nat.size` and the asymptotic parameter taken over `ℝ`. The reusable cost surface (`costBound`, the
`costs` carrier, `mkCosts`, and their companion lemmas) is owned by
`Ch4.Remark_4_8_4_Cost`. Statements only; every proof body is `:= sorry`.
-/

public section

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι]

/-- Remark 4.8.4: both the procedures to encode and decode a value `a` run in time `O(len(n)^2)`.
For a concrete cost carrier `C` of the §4.6.2 scheme — pairwise-coprime moduli `nᵢ` with product
`n = ∏ᵢ nᵢ`, a size bound `N` dominating it, and the explicit encode/decode run-time functions —
the encode run time and the decode run time are each big-`O` of `len(n)^2`, where the source's `len`
is `Nat.size` and the estimate is taken over `ℝ`. The two clauses are exactly the source's "both the
procedures to encode and decode". -/
theorem costs_encode_decode_bigO (C : costs ι ℝ) :
    (C.encodeRunTime =O[atTop]
        (fun _ : ℕ ↦ ((Nat.size (∏ i, C.modulus i) : ℕ) : ℝ) ^ 2)) ∧
      (C.decodeRunTime =O[atTop]
        (fun _ : ℕ ↦ ((Nat.size (∏ i, C.modulus i) : ℕ) : ℝ) ^ 2)) :=
  sorry

end CRTWithErrors

-- Canonical anchors underlying the source's cost claim but not restated by the remark: the
-- asymptotic vocabulary `Asymptotics.IsBigO`, the chapter's length owner `Nat.size`, and the CRT
-- infrastructure of the scheme.
#check Asymptotics.IsBigO
#check Nat.size
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check CRTWithErrors.costBound

end


@[expose] public section

namespace ANT.Ch4

open ANTLocal.IntRAM

/-- The code's actual encoding and decoding algorithms both take quadratic
time in the length of the product of the moduli. -/
theorem sourceCRTCode_actual_time :
    ∃ encode decode : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (k : ℕ) (moduli received : Fin k → ℕ) (a M P : ℕ),
        (∀ i, 1 < moduli i ∧ received i < moduli i) →
        Pairwise (fun i j ↦ Nat.Coprime (moduli i) (moduli j)) →
        let n : ℕ := ∏ i, moduli i
        a ≤ M → 0 < P → 2 * M * P ^ 2 < n →
        let bound := K * (bitLength n : ℝ) ^ 2
        ComputesWithin encode ((a : ℤ) :: List.ofFn (fun i ↦ (moduli i : ℤ)))
          (List.ofFn (fun i ↦ (a % moduli i : ℕ))) bound C d ∧
        ComputesWithin decode
          ([(M : ℤ), (P : ℤ)] ++ (List.ofFn (fun i ↦ [(moduli i : ℤ), (received i : ℤ)])).flatten)
          (match sourceCRTDecode moduli received M P with
           | none => [0]
           | some value => [1, value]) bound C d := by
  sorry

end ANT.Ch4
