/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
public import Mathlib.Data.ZMod.Factorial

/-!
# Theorem 12.1.2 (Shoup, §12.1 "The Legendre symbol")

Gauss' lemma: for an odd prime `p` and an integer `a` not divisible by `p`, let
`α_j = j * a mod p` for `j = 1, …, (p - 1) / 2`, and let `n` be the number of `j` for which
`α_j > p / 2`. Then `(a | p) = (-1) ^ n`.

Translation dictionary: `(a | p)` is `legendreSym p a`; the least nonnegative residue
`x mod p` is `(x : ZMod p).val`; the index range `1, …, (p - 1) / 2` is
`Finset.Ico 1 ((p - 1) / 2).succ`; and `n` is `gaussCount p a`. Mathlib's canonical
`ZMod.gauss_lemma` counts over `Ico 1 (p / 2).succ`, which agrees with the source interval for
odd `p`; `gaussCount_eq_mathlib` records that reindexing as a companion (the source body
numbers this result Theorem 12.2).
-/

open Finset

namespace legendreSym

public section

/-- The indices `j = 1, …, (p - 1) / 2` for which the least nonnegative residue of `j * a`
modulo `p` is strictly larger than `p / 2`. -/
def gaussResidues (p : ℕ) (a : ℤ) : Finset ℕ :=
  (Ico 1 ((p - 1) / 2).succ).filter
    (fun j ↦ p / 2 < ((j : ZMod p) * (a : ZMod p)).val)

/-- The source's number `n` of residues `α_j = j * a mod p` exceeding `p / 2`. -/
def gaussCount (p : ℕ) (a : ℤ) : ℕ :=
  (gaussResidues p a).card

/-- Membership in the source residue set: `j` is one of `1, …, (p - 1) / 2` and the least
nonnegative residue of `j * a` modulo `p` exceeds `p / 2`. -/
theorem mem_gaussResidues {p : ℕ} {a : ℤ} {j : ℕ} :
    j ∈ gaussResidues p a ↔
      1 ≤ j ∧ j ≤ (p - 1) / 2 ∧
        p / 2 < ((j : ZMod p) * (a : ZMod p)).val :=
  by
    simp [gaussResidues, and_assoc, Nat.lt_succ_iff]

/-- The source count `n` equals mathlib's Gauss-lemma count over `Ico 1 (p / 2).succ` with
factors written as `a * x`; for odd `p` the two index intervals and residue conditions agree. -/
theorem gaussCount_eq_mathlib {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    gaussCount p a =
      ((Ico 1 (p / 2).succ).filter (fun x ↦ p / 2 < (a * x.cast : ZMod p).val)).card :=
  by
    have hpodd := (Fact.out : p.Prime).odd_of_ne_two hp2
    have h : (p - 1) / 2 = p / 2 := by
      have ho := Nat.odd_iff.mp hpodd
      omega
    simp [gaussCount, gaussResidues, h, mul_comm]

/-- Theorem 12.1.2 (Gauss' lemma): for an odd prime `p` and an integer `a` not divisible by `p`,
the Legendre symbol `(a | p)` equals `(-1) ^ n`, where `n` is the number of
`j = 1, …, (p - 1) / 2` for which the least nonnegative residue of `j * a` modulo `p` exceeds
`p / 2`. -/
theorem gaussLemma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    legendreSym p a = (-1 : ℤ) ^ gaussCount p a :=
  by
    have hhalf : (p - 1) / 2 = p / 2 := by
      obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
      omega
    simpa only [gaussCount, gaussResidues, hhalf, mul_comm] using
      (ZMod.gauss_lemma hp2
        (fun hz ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz)))

end

end legendreSym
