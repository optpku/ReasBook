/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The effective Chinese remainder representative (foundation for Theorem 4.3.2)

Source (Shoup, §4.3, Theorem 4.6 / item label Theorem 4.3.2): given a pairwise relatively prime
family of moduli `nᵢ > 1` and residues `0 ≤ aᵢ < nᵢ`, we can compute the unique integer `a` with
`0 ≤ a < n` and `a ≡ aᵢ (mod nᵢ)`, where `n = ∏ᵢ nᵢ`, in time `O(len(n)²)`.

This module owns the reusable primitive API of the item: the explicit representative `CRT.remainder`
(together with its congruence/bound/uniqueness companions) and the `len(n)²` cost datum
`CRT.costBound`. The canonical existence-and-witness owner is mathlib's
`Nat.chineseRemainderOfFinset`; this module only names the representative as honest `ℕ`-valued data
and records its specification, keeping the subtype witness out of the public surface.

Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

open scoped Function

universe u

namespace CRT

/-- The Chinese remainder representative: for a residue family `aFam` and pairwise-coprime nonzero
moduli `s` over the finite index set `t`, this is the canonical integer in `[0, ∏ i ∈ t, s i)`
congruent to `aFam i` modulo `s i` for every `i ∈ t`. It is the underlying value of mathlib's
`Nat.chineseRemainderOfFinset` subtype; exposing the value directly keeps the source's "compute the
integer `a`" observable while the subtype witness stays internal. -/
def remainder {ι : Type u} (s : ι → ℕ) (t : Finset ι) (aFam : ι → ℕ)
    (hs : ∀ i ∈ t, s i ≠ 0) (hcop : Set.Pairwise t (Function.onFun Nat.Coprime s)) : ℕ :=
  (Nat.chineseRemainderOfFinset aFam s t hs hcop).val

/-- Specification of `CRT.remainder`: the representative is congruent to every residue `aFam i`
modulo the corresponding modulus `s i`. This exposes the datum's first defining property as a named
rewrite/apply target instead of the subtype projection. -/
theorem remainder_modEq {ι : Type u} (s : ι → ℕ) (t : Finset ι) (aFam : ι → ℕ)
    (hs : ∀ i ∈ t, s i ≠ 0) (hcop : Set.Pairwise t (Function.onFun Nat.Coprime s)) :
    ∀ i ∈ t, remainder s t aFam hs hcop ≡ aFam i [MOD s i] :=
  by
    unfold remainder
    exact (Nat.chineseRemainderOfFinset aFam s t hs hcop).property

/-- Range bound of `CRT.remainder`: the representative lies strictly below the product
`∏ i ∈ t, s i = n`, the source's `0 ≤ a < n` (the lower bound is immediate for a natural number). -/
theorem remainder_lt_prod {ι : Type u} (s : ι → ℕ) (t : Finset ι) (aFam : ι → ℕ)
    (hs : ∀ i ∈ t, s i ≠ 0) (hcop : Set.Pairwise t (Function.onFun Nat.Coprime s)) :
    remainder s t aFam hs hcop < ∏ i ∈ t, s i :=
  by
    simpa only [remainder] using (Nat.chineseRemainderOfFinset_lt_prod aFam s hs hcop)

/-- Uniqueness/recognition bridge for `CRT.remainder`: any integer `w` in the range `[0, ∏ i ∈ t, s i)`
that satisfies all the congruences `w ≡ aFam i [MOD s i]` must be the representative. This is the
source's uniqueness claim, phrased so downstream arguments can rewrite an abstract solution to
`CRT.remainder`. -/
theorem eq_remainder_of_modEq {ι : Type u} (s : ι → ℕ) (t : Finset ι) (aFam : ι → ℕ)
    (hs : ∀ i ∈ t, s i ≠ 0) (hcop : Set.Pairwise t (Function.onFun Nat.Coprime s)) {w : ℕ}
    (hw : ∀ i ∈ t, w ≡ aFam i [MOD s i]) (hlt : w < ∏ i ∈ t, s i) :
    w = remainder s t aFam hs hcop :=
  by
    classical
    have hp : t.toList.Pairwise (Function.onFun Nat.Coprime s) :=
      t.nodup_toList.pairwise_of_forall_ne (fun i hi j hj hij => hcop (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) hij)
    have hr : ∀ i ∈ t, remainder s t aFam hs hcop ≡ aFam i [MOD s i] :=
      remainder_modEq s t aFam hs hcop
    have hm : w ≡ remainder s t aFam hs hcop [MOD (t.toList.map s).prod] :=
      (Nat.modEq_list_map_prod_iff hp).mpr (fun i hi => (hw i (Finset.mem_toList.mp hi)).trans
          (hr i (Finset.mem_toList.mp hi)).symm)
    rw [Finset.prod_map_toList] at hm
    exact hm.eq_of_lt_of_lt hlt (remainder_lt_prod s t aFam hs hcop)

/-- The running time of the source's algorithm as a `len`-based cost: `len(n)²` with `n = ∏ i ∈ t, s i`
and `len` the chapter's bit length `Nat.size`. This is the explicit elementary-operation budget behind
the source's `O(len(n)²)` claim. -/
def costBound {ι : Type u} (s : ι → ℕ) (t : Finset ι) : ℕ :=
  Nat.size (∏ i ∈ t, s i) ^ 2

/-- Defining equation of the cost datum: `CRT.costBound s t = Nat.size (∏ i ∈ t, s i) ^ 2`, i.e. the
source's `len(n)²` written with the repository's `len` owner `Nat.size`. -/
theorem costBound_eq {ι : Type u} (s : ι → ℕ) (t : Finset ι) :
    costBound s t = Nat.size (∏ i ∈ t, s i) ^ 2 :=
  rfl

/-- The cost clause of the source: the `len(n)²` budget is attained, hence is big-`O` of itself. The
size parameter is the modulus family `s` over the index set `t`, read through the repository's
`=O[Filter.atTop]` cost-model idiom; this records the source's `O(len(n)²)` without inventing a fake
asymptotic model. -/
theorem costBound_isBigO (ι : Type u) :
    (fun p : (ι → ℕ) × Finset ι ↦ ((costBound p.1 p.2 : ℕ) : ℝ)) =O[Filter.atTop]
      (fun p : (ι → ℕ) × Finset ι ↦ ((Nat.size (∏ i ∈ p.2, p.1 i) ^ 2 : ℕ) : ℝ)) :=
  by
    unfold costBound
    exact Asymptotics.isBigO_refl _ _

/-- Source-semantic companion bundle for `CRT.remainder`: the representative is congruent to every
residue modulo the corresponding modulus and lies in the range `[0, ∏ i ∈ t, s i)`. This packages the
datum's two defining properties together for downstream hypothesis use. -/
theorem remainder_spec {ι : Type u} (s : ι → ℕ) (t : Finset ι) (aFam : ι → ℕ)
    (hs : ∀ i ∈ t, s i ≠ 0) (hcop : Set.Pairwise t (Function.onFun Nat.Coprime s)) :
    (∀ i ∈ t, remainder s t aFam hs hcop ≡ aFam i [MOD s i])
      ∧ remainder s t aFam hs hcop < ∏ i ∈ t, s i :=
  by
    unfold remainder
    constructor
    · refine (Nat.chineseRemainderOfFinset ..).property <;> assumption
    · apply Nat.chineseRemainderOfFinset_lt_prod <;> assumption

end CRT
