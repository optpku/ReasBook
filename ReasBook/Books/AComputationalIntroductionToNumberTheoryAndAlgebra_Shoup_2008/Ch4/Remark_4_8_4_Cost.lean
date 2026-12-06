/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_8_1
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Size

open Filter Asymptotics
open scoped Topology

/-!
# Cost owner for Remark 4.8.4 (source §4.6.2): the encode/decode running times of
Chinese remaindering with errors

Shoup §4.6.2 ("Application: Chinese remaindering with errors") closes its description of the
scheme of Definition 4.8.1 / Algorithm 4.8.1 with the observation

> "One easily checks that both the procedures to encode and decode a value `a` run in time
> `O(len(n)^2)`."

Here Alice encodes a value `a` with `0 ≤ a < n := ∏ᵢ nᵢ` as the residue tuple `a ↦ (a mod nᵢ)`, and
Bob decodes a received tuple by the three-step procedure of Algorithm 4.8.1. The source's `len` is
this repository's `Nat.size`, so the asserted bound is `O(Nat.size (∏ᵢ nᵢ) ^ 2)` elementary bit
operations for each of the two procedures.

This module owns the reusable cost surface: the `Prop`-valued asymptotic comparison `costBound`, the
`Type`-valued procedure-cost carrier `costs` (the source's modulus family together with explicit
encode/decode running-time functions measured against the quadratic bound), the structure floor
`mkCosts`, and the companion `_iff`/`_def` lemmas. The source-facing labeled entry
`CRTWithErrors.costs_encode_decode_bigO` of `Ch4/Remark_4_8_4.lean` is the thin bridge specializing
`costBound` to the concrete CRT modulus `n = ∏ᵢ nᵢ` with `len = Nat.size`.

## Translation

* The source's `n = ∏ᵢ nᵢ` is the concrete product modulus; the asymptotic parameter of `len(n)^2`
  is a size bound `N` with `∏ᵢ nᵢ ≤ N`, so the run-time functions are functions of `N` and the
  bound is `fun N ↦ (N : 𝕜)^2`.
* `len` is `Nat.size`, the chapter's established reading (`Ch4/Remark_4_7_2.lean`,
  `Ch4/Remark_4_10_1.lean`, `Ch3/Definition_3_9_2.lean`).
* `O(·)` reuses the chapter's `=O[atTop]` idiom over a ground normed field `𝕜` (specialized to `ℝ`
  in the source-facing bridge), as in `Ch3/Remark_3_3_1.lean`,
  `Ch4/Assumption_4_4_2_Cost.lean`, and `Ch4/Remark_4_7_2.lean`.
* The two procedures are kept as two atomic clauses (encode, decode), matching the source's
  "both the procedures to encode and decode".
-/

public section

namespace CRTWithErrors

universe u v

variable {ι : Type u} [Fintype ι]
variable {𝕜 : Type v} [NormedField 𝕜]

/-- The reusable cost predicate: the actual run time `actual` is big-`O` of the allowed run time
`allowed`, written in the chapter's `=O[atTop]` form. `allowed` and `actual` are functions of a size
parameter (here the modulus bound `N` of the CRT scheme), so the source's `O(len(n)^2)` is the
specialization `allowed N = (N : 𝕜)^2`. -/
def costBound (𝕜 : Type v) [NormedField 𝕜] (allowed actual : ℕ → 𝕜) : Prop :=
  actual =O[atTop] allowed

/-- Unfolding companion for `costBound`: the predicate holds exactly when the actual run time is
big-`O` of the allowed run time, exposing the underlying `Asymptotics.IsBigO` so downstream users
can apply or rewrite with it directly. -/
theorem costBound_iff {𝕜 : Type v} [NormedField 𝕜] (allowed actual : ℕ → 𝕜) :
    costBound 𝕜 allowed actual ↔ actual =O[atTop] allowed :=
  sorry

/-- The concrete procedure-cost carrier of the source's scheme: the pairwise-coprime modulus family
`nᵢ` with product `n = ∏ᵢ nᵢ`, a size bound `N` on that product, and the explicit encode/decode
running-time functions together with their bit-cost accounting. The two `IsBigO` fields are the
source's `O(len(n)^2)` obligations; they are `Prop`-valued proof debt, while every datum itself
(the moduli, the bound, and the running-time functions) is explicit `Type`-valued data. -/
structure costs (ι : Type u) [Fintype ι] (𝕜 : Type v) [NormedField 𝕜] where
  /-- The moduli `n 1, …, n k` of the source's pairwise relatively prime family. -/
  modulus : ι → ℕ
  /-- The source's hypothesis that the moduli are positive. -/
  modulus_pos : ∀ i, 0 < modulus i
  /-- The source's hypothesis that the moduli are relatively prime in pairs. -/
  modulus_coprime : Pairwise (fun i j ↦ (modulus i).Coprime (modulus j))
  /-- A size bound `N` on the product modulus: `∏ᵢ nᵢ ≤ N`. This is the parameter of the
  source's `O(len(n)^2)` estimate, with `len(n) = Nat.size (∏ᵢ nᵢ) ≤ Nat.size N`. -/
  bound : ℕ
  /-- The source's bound `∏ᵢ nᵢ ≤ N`. -/
  modulus_prod_le : (∏ i, modulus i) ≤ bound
  /-- The encode procedure's elementary bit-operation count as a function of the size parameter
  `N`. -/
  encodeTime : ℕ → ℕ
  /-- The decode procedure's elementary bit-operation count as a function of the size parameter
  `N`. -/
  decodeTime : ℕ → ℕ
  /-- The encode procedure's run time as a function of the size parameter `N`. -/
  encodeRunTime : ℕ → 𝕜
  /-- The decode procedure's run time as a function of the size parameter `N`. -/
  decodeRunTime : ℕ → 𝕜
  /-- The source's assertion that the encode procedure runs in time `O(len(n)^2)`, measured
  against the quadratic bound `fun N ↦ (N : 𝕜)^2`. -/
  encode_landau : encodeRunTime =O[atTop] (fun N : ℕ ↦ (N : 𝕜) ^ 2)
  /-- The source's assertion that the decode procedure runs in time `O(len(n)^2)`, measured
  against the quadratic bound `fun N ↦ (N : 𝕜)^2`. -/
  decode_landau : decodeRunTime =O[atTop] (fun N : ℕ ↦ (N : 𝕜) ^ 2)

/-- The structure floor: an explicit construction of a `costs` carrier from the source's concrete
data — a positive pairwise coprime modulus family, a size bound `N` dominating the product modulus,
and explicit encode/decode running-time and bit-count functions. The two `IsBigO` fields are the
caller's cost obligations; the constructor stores exactly the supplied data and hides nothing. -/
def mkCosts (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j))) (N : ℕ)
    (hN : (∏ i, n i) ≤ N) (encT decT : ℕ → ℕ) (encRT decRT : ℕ → 𝕜)
    (henc : encRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2))
    (hdec : decRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2)) : costs ι 𝕜 where
  modulus := n
  modulus_pos := hn
  modulus_coprime := hcop
  bound := N
  modulus_prod_le := hN
  encodeTime := encT
  decodeTime := decT
  encodeRunTime := encRT
  decodeRunTime := decRT
  encode_landau := henc
  decode_landau := hdec

/-- Companion equation for the structure floor: the modulus family of `mkCosts n …` is exactly the
supplied `n`, so downstream users can recover the source's moduli from a constructed carrier. -/
theorem mkCosts_modulus (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j))) (N : ℕ)
    (hN : (∏ i, n i) ≤ N) (encT decT : ℕ → ℕ) (encRT decRT : ℕ → 𝕜)
    (henc : encRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2))
    (hdec : decRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2)) :
    (mkCosts n hn hcop N hN encT decT encRT decRT henc hdec).modulus = n :=
  sorry

/-- Companion equation for the structure floor: the size bound of `mkCosts …` is exactly the
supplied `N`. -/
theorem mkCosts_bound (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j))) (N : ℕ)
    (hN : (∏ i, n i) ≤ N) (encT decT : ℕ → ℕ) (encRT decRT : ℕ → 𝕜)
    (henc : encRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2))
    (hdec : decRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2)) :
    (mkCosts n hn hcop N hN encT decT encRT decRT henc hdec).bound = N :=
  sorry

/-- Companion unfolding equation for the encode run time of a constructed carrier. -/
theorem mkCosts_encodeRunTime (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j))) (N : ℕ)
    (hN : (∏ i, n i) ≤ N) (encT decT : ℕ → ℕ) (encRT decRT : ℕ → 𝕜)
    (henc : encRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2))
    (hdec : decRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2)) :
    (mkCosts n hn hcop N hN encT decT encRT decRT henc hdec).encodeRunTime = encRT :=
  sorry

/-- Companion unfolding equation for the decode run time of a constructed carrier. -/
theorem mkCosts_decodeRunTime (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hcop : Pairwise (fun i j ↦ (n i).Coprime (n j))) (N : ℕ)
    (hN : (∏ i, n i) ≤ N) (encT decT : ℕ → ℕ) (encRT decRT : ℕ → 𝕜)
    (henc : encRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2))
    (hdec : decRT =O[atTop] (fun k : ℕ ↦ (k : 𝕜) ^ 2)) :
    (mkCosts n hn hcop N hN encT decT encRT decRT henc hdec).decodeRunTime = decRT :=
  sorry

/-- The encode clause of the source's cost claim, stated atomically: if the carrier's encode run
time satisfies `costBound` against the quadratic bound, then it is big-`O` of
`fun N ↦ (N : 𝕜)^2`. -/
theorem costs_encode_isBigO (C : costs ι 𝕜)
    (h : costBound 𝕜 (fun N : ℕ ↦ (N : 𝕜) ^ 2) C.encodeRunTime) :
    C.encodeRunTime =O[atTop] (fun N : ℕ ↦ (N : 𝕜) ^ 2) :=
  sorry

/-- The decode clause of the source's cost claim, stated atomically: if the carrier's decode run
time satisfies `costBound` against the quadratic bound, then it is big-`O` of
`fun N ↦ (N : 𝕜)^2`. -/
theorem costs_decode_isBigO (C : costs ι 𝕜)
    (h : costBound 𝕜 (fun N : ℕ ↦ (N : 𝕜) ^ 2) C.decodeRunTime) :
    C.decodeRunTime =O[atTop] (fun N : ℕ ↦ (N : 𝕜) ^ 2) :=
  sorry

/-- Bridge identifying the source's parameter: the CRT product modulus of a carrier is bounded by
its size parameter, `∏ᵢ nᵢ ≤ N`, so the source's `len(n) = Nat.size (∏ᵢ nᵢ)` is at most
`Nat.size N`. This is the quantity against which the `O(len(n)^2)` estimate is read. -/
theorem modulus_prod_le_size (C : costs ι 𝕜) :
    Nat.size (∏ i, C.modulus i) ≤ Nat.size C.bound :=
  sorry

/-- Bridge from the general cost surface to the source's literal `len(n)^2`: with the source's
`len = Nat.size`, the cost predicate at the modulus-size parameter is exactly the statement that the
actual run time is big-`O` of `fun _ ↦ (Nat.size (∏ᵢ nᵢ) : 𝕜)^2`. -/
theorem costBound_len (C : costs ι 𝕜) (actual : ℕ → 𝕜) :
    costBound 𝕜 (fun _ : ℕ ↦ ((Nat.size (∏ i, C.modulus i) : ℕ) : 𝕜) ^ 2) actual
      ↔ actual =O[atTop] (fun _ : ℕ ↦ ((Nat.size (∏ i, C.modulus i) : ℕ) : 𝕜) ^ 2) :=
  sorry

end CRTWithErrors

-- Canonical anchors for this cost owner: the asymptotic vocabulary, the chapter's `len` owner, the
-- CRT infrastructure of the scheme, and the new cost surface.
#check Asymptotics.IsBigO
#check Nat.size
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check CRTWithErrors.costBound
#check CRTWithErrors.costs
#check CRTWithErrors.mkCosts

end
