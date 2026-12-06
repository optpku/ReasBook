/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.NormNum

/-!
# The CRT congruence class and the explicit Chinese remainder solution

The proof of the Chinese remainder theorem (the source's Theorem 2.6) picks, for a pairwise
relatively prime family of moduli `n₁, …, n_k`, multipliers `nⱼ* := n / nⱼ` and inverses
`tⱼ := (nⱼ*)⁻¹ (mod nⱼ)`, and sets `eⱼ := nⱼ* · tⱼ`. Property (2.6) says `eⱼ ≡ 1 (mod nⱼ)` and
`eⱼ ≡ 0 (mod nᵢ)` for `i ≠ j`; then `a := ∑ⱼ aⱼ eⱼ` solves `a ≡ aⱼ (mod nⱼ)`.

This module owns the reusable integer-level vocabulary for that construction: the auxiliary
`t`, the congruence-class predicate `congruenceClass` (2.6), the explicit combination
`crtSolution`, and the spec/uniqueness lemmas. The textbook data for the case
`n₁, n₂, n₃ = 3, 5, 7` lives in `Ch2/Exercise_2_4_1.lean`, which imports this file.
-/
public section

namespace CRTDataset

variable {ι : Type} [Fintype ι]

/-- The multiplier `nⱼ*` of the proof of Theorem 2.6: the product of all moduli except the `j`-th,
returned as an integer so that signed moduli and negative values are handled literally. -/
def t [DecidableEq ι] (z : ι → ℤ) (j : ι) : ℤ :=
  ∏ i ∈ Finset.univ.erase j, z i

/-- The congruence class (2.6) of the CRT idempotents: `e j ≡ 1 (mod z j)` and, for `i ≠ j`,
`e j ≡ 0 (mod z i)`. -/
def congruenceClass (z e : ι → ℤ) : Prop :=
  (∀ j, e j ≡ 1 [ZMOD z j]) ∧ ∀ i j, i ≠ j → e j ≡ 0 [ZMOD z i]

/-- Unfolding of `congruenceClass` into its two component clauses. -/
theorem congruenceClass_iff {z e : ι → ℤ} :
    congruenceClass z e ↔ (∀ j, e j ≡ 1 [ZMOD z j]) ∧ ∀ i j, i ≠ j → e j ≡ 0 [ZMOD z i] :=
  sorry

/-- The explicit solution of the system `a ≡ r j (mod z j)` used by the proof of Theorem 2.6:
the combination `∑ⱼ r j * e j`. -/
def crtSolution (r e : ι → ℤ) : ℤ :=
  ∑ j, r j * e j

/-- Spec of `crtSolution`: if the family `e` satisfies (2.6) for the moduli `z`, the combination
`∑ⱼ r j * e j` is congruent to `r j` modulo `z j` for every index `j`. -/
theorem crtSolution_spec {z e r : ι → ℤ} (he : congruenceClass z e) (j : ι) :
    crtSolution r e ≡ r j [ZMOD z j] :=
  sorry

/-- Uniqueness of a solution of the system modulo the product of the moduli: if `e` satisfies (2.6)
for the nonzero pairwise coprime family `z`, then `a` solves `a ≡ r j (mod z j)` for every `j`
exactly when `a ≡ ∑ⱼ r j * e j (mod ∏ⱼ z j)`. -/
theorem crtSolution_unique [DecidableEq ι] {z e r : ι → ℤ}
    (hz : ∀ j, z j ≠ 0)
    (hpair : ∀ i j : ι, i ≠ j → Int.gcd (z i) (z j) = 1)
    (he : congruenceClass z e) (a : ℤ) :
    (∀ j, a ≡ r j [ZMOD z j]) ↔ a ≡ crtSolution r e [ZMOD ∏ j, z j] :=
  sorry

/-- Uniqueness of the idempotent family up to the product modulus: any two families satisfying
(2.6) for the same nonzero pairwise coprime moduli are componentwise congruent modulo
`∏ᵢ z i`. -/
theorem congruenceClass_unique_mod_prod [DecidableEq ι] {z e e' : ι → ℤ}
    (hz : ∀ j, z j ≠ 0)
    (hpair : ∀ i j : ι, i ≠ j → Int.gcd (z i) (z j) = 1)
    (he : congruenceClass z e) (he' : congruenceClass z e') (j : ι) :
    e j ≡ e' j [ZMOD ∏ i, z i] :=
  sorry

end CRTDataset

end
