/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The Miller–Rabin set `L′ₙ` and Algorithm MR (source §10.2, Algorithm 10.3.1)

This module owns the reusable primitives of the Miller–Rabin primality test of Shoup §10.2 and
its algorithmic form `MR` of Algorithm 10.3.1:

* `millerRabinNonzero n`, the source's `Zₙ⁺`, the non-zero residue classes modulo `n`;
* `millerRabinSet n`, the source's `L′ₙ`, defined from the decomposition `n - 1 = t · 2 ^ h`
  with `t` odd, as the residues `α ≠ 0` with `α ^ (n - 1) = 1` and, for every `j < h`, the
  implication `α ^ (t · 2 ^ (j + 1)) = 1 → α ^ (t · 2 ^ j) = 1 ∨ α ^ (t · 2 ^ j) = -1`;
* `millerRabin n k αs`, the deterministic core of Algorithm MR on input `(n, k)` with the `k`
  sampled residues `αs : Fin k → ZMod n`.

The two components of the decomposition `n - 1 = t · 2 ^ h` are the internal definitions
`millerRabinOddPart` and `millerRabinTwoExp`, so downstream users rely on the membership
specification `mem_millerRabinSet` rather than unfolding the set-builder. Only the `Prop`-valued
specification lemmas are deferred; the set and the `Bool`-valued procedure are explicit data.
-/

public section

namespace Ch10

/-- The source's `Zₙ⁺` (Shoup §10.1): the set of non-zero residue classes modulo `n`, i.e. the
elements of `ZMod n` other than `0`. -/
def millerRabinNonzero (n : ℕ) : Set (ZMod n) := {a | a ≠ 0}

/-- Membership in `Zₙ⁺` is exactly being a non-zero residue class: a residue `a` lies in
`millerRabinNonzero n` if and only if `a ≠ 0`. -/
theorem mem_millerRabinNonzero (n : ℕ) (a : ZMod n) :
    a ∈ millerRabinNonzero n ↔ a ≠ 0 :=
  Iff.rfl

/-- `h`, the exponent of `2` in the source decomposition `n - 1 = t · 2 ^ h` of §10.2: the
`2`-adic valuation of `n - 1`. -/
def millerRabinTwoExp (n : ℕ) : ℕ := padicValNat 2 (n - 1)

/-- `t`, the odd part in the source decomposition `n - 1 = t · 2 ^ h` of §10.2: the quotient
`(n - 1) / 2 ^ h`, with `h = millerRabinTwoExp n`. -/
def millerRabinOddPart (n : ℕ) : ℕ := (n - 1) / 2 ^ millerRabinTwoExp n

/-- The source's `L′ₙ` (Shoup §10.2). With `n - 1 = t · 2 ^ h`, a residue `α` lies in `L′ₙ` when
`α ≠ 0`, `α ^ (n - 1) = 1`, and for every `j` with `0 ≤ j < h` the implication
`α ^ (t · 2 ^ (j + 1)) = 1 → α ^ (t · 2 ^ j) = 1 ∨ α ^ (t · 2 ^ j) = -1` holds. The `t` and `h`
components are the internal definitions `millerRabinOddPart` and `millerRabinTwoExp`. -/
def millerRabinSet (n : ℕ) : Set (ZMod n) :=
  {a | a ≠ 0 ∧ a ^ (n - 1) = 1 ∧
    ∀ j ∈ Finset.range (millerRabinTwoExp n),
      a ^ (millerRabinOddPart n * 2 ^ (j + 1)) = 1 →
        a ^ (millerRabinOddPart n * 2 ^ j) = 1 ∨
          a ^ (millerRabinOddPart n * 2 ^ j) = -1}

/-- Decidability of membership in `L′ₙ`: the source notes (§10.2) that "testing whether a given
`α ∈ Zₙ⁺` belongs to `L′ₙ` can be done using the following procedure", so membership is a
computable predicate. This instance makes the set-builder predicate reducible by `decide`, which
`millerRabin` needs for its membership test. -/
instance instDecidablePredMemMillerRabinSet (n : ℕ) :
    DecidablePred (· ∈ millerRabinSet n) := fun a =>
  inferInstanceAs (Decidable (a ≠ 0 ∧ a ^ (n - 1) = 1 ∧
    ∀ j ∈ Finset.range (millerRabinTwoExp n),
      a ^ (millerRabinOddPart n * 2 ^ (j + 1)) = 1 →
        a ^ (millerRabinOddPart n * 2 ^ j) = 1 ∨
          a ^ (millerRabinOddPart n * 2 ^ j) = -1))

/-- Membership specification for the source's `L′ₙ`: a residue `a` lies in `millerRabinSet n` if
and only if `a ≠ 0`, `a ^ (n - 1) = 1`, and the defining implication of §10.2 holds for every
`j < h = millerRabinTwoExp n`. This is the intended public surface: downstream statements use it
rather than unfolding the set-builder. -/
theorem mem_millerRabinSet (n : ℕ) (a : ZMod n) :
    a ∈ millerRabinSet n ↔
      a ≠ 0 ∧ a ^ (n - 1) = 1 ∧
        ∀ j ∈ Finset.range (millerRabinTwoExp n),
          a ^ (millerRabinOddPart n * 2 ^ (j + 1)) = 1 →
            a ^ (millerRabinOddPart n * 2 ^ j) = 1 ∨
              a ^ (millerRabinOddPart n * 2 ^ j) = -1 :=
  Iff.rfl

/-- The source's remark that `L′ₙ ⊆ Zₙ⁺` (Shoup §10.2: "It is clear from the definition that
`L′ₙ ⊆ Lₙ`", together with `Lₙ ⊆ Zₙ⁺`): every element of `millerRabinSet n` is a non-zero residue
class, i.e. lies in `millerRabinNonzero n`. -/
theorem millerRabinSet_subset_nonzero (n : ℕ) :
    millerRabinSet n ⊆ millerRabinNonzero n :=
  sorry

/-- The deterministic core of Algorithm MR (source §10.3.1) on input `(n, k)` together with the
`k` sampled residues `αs : Fin k → ZMod n` standing for the `k` independent draws
`α ← Zₙ⁺`: return `true` if `n = 2`; return `false` if `n` is even; otherwise return `true`
exactly when every sampled residue lies in the Miller–Rabin set `millerRabinSet n` (the source's
`if α ∉ L′ₙ return false`, so that `true` is returned only if no round rejects). -/
def millerRabin (n k : ℕ) (αs : Fin k → ZMod n) : Bool :=
  if n = 2 then true
  else if 2 ∣ n then false
  else decide (∀ i, αs i ∈ millerRabinSet n)

/-- The verdict specification of Algorithm MR under the source's input hypothesis `n > 1`: for
`2 ≤ n` the procedure `millerRabin n k αs` returns `true` if and only if `n = 2`, or `n` is odd
and every sampled residue lies in `L′ₙ = millerRabinSet n`. This recovers the source's three
branches as a single characterization. -/
theorem millerRabin_eq_true_iff {n k : ℕ} (hn : 2 ≤ n) (αs : Fin k → ZMod n) :
    millerRabin n k αs = true ↔
      n = 2 ∨ (¬ 2 ∣ n ∧ ∀ i, αs i ∈ millerRabinSet n) :=
  sorry

end Ch10
