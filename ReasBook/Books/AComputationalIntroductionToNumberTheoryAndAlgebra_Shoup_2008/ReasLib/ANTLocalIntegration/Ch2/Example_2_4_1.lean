/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_4_1

/-!
# Example 2.4.1: the Chinese remainder table for `n₁ = 3`, `n₂ = 5`

The source prints this worked example as Example 2.6, in §2.4 on the Chinese remainder theorem
(Theorem 2.6 = this chapter's Theorem 2.4.1). For `n₁ = 3` and `n₂ = 5` it tabulates the two
residue rows

`a`        `0 1 2 3 4 5 6 7 8 9 10 11 12 13 14`
`a % 3`    `0 1 2 0 1 2 0 1 2  0  1  2  0  1  2`
`a % 5`    `0 1 2 3 4 0 1 2 3  4  0  1  2  3  4`

of the reduction map `τ : I_15 → I_3 × I_5`, `τ a = (a % 3, a % 5)` for `a ∈ I_15 = {0, …, 14}`.
The source observes that as `a` ranges from `0` to `14`, the pairs `(a % 3, a % 5)` range over
all pairs `(a₁, a₂) ∈ I_3 × I_5`, with every pair being hit exactly once; equivalently `τ` is a
bijection, the special case `k = 2` of the "more concrete" reading of Theorem 2.4.1.

The general existence and uniqueness content is owned by `Ch2.Theorem_2_4_1` and by
`Nat.chineseRemainderOfFinset`; the declarations below specialize that framework to the two moduli
`3` and `5` and record the table as computable data plus its `Prop`-valued properties.
-/

public section

namespace CRTPair

/-- The reduction map `τ : I_15 → I_3 × I_5` of the worked example,
`τ a = (a % 3, a % 5)` on the natural numbers. Its values on `a = 0, 1, …, 14` are exactly the
rows tabulated in the source. -/
def pairMap (a : ℕ) : ℕ × ℕ :=
  (a % 3, a % 5)

/-- First tabulated row of the worked example: the residue `a mod 3`. -/
def pairMap3 (a : ℕ) : ℕ :=
  a % 3

/-- Second tabulated row of the worked example: the residue `a mod 5`. -/
def pairMap5 (a : ℕ) : ℕ :=
  a % 5

/-- The combined modulus `n = n₁ · n₂ = 3 · 5 = 15` of the worked example, the
cardinality of the residue range `I_15 = {0, …, 14}`. -/
theorem prod_moduli_three_five : (3 : ℕ) * 5 = 15 :=
  sorry

/-- The source's reduction map `τ : I_n → I_{n₁} × I_{n₂}` for the moduli
`n₁ = 3`, `n₂ = 5`, `n = 15`, restricted to the complete residue range `I_15 = {0, …, 14}` of the
table and valued in `Fin 3 × Fin 5`, so that its components carry their residue-range proofs. -/
def pairMap3_5_restricted : {a : ℕ // a < 15} → Fin 3 × Fin 5 :=
  fun a ↦ (⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩, ⟨a.1 % 5, Nat.mod_lt _ (by decide)⟩)

/-- For the moduli `n₁ = 3`, `n₂ = 5`, the source's observation "with every pair being hit exactly once" for the
moduli `n₁ = 3`, `n₂ = 5`. The range-restricted reduction map `τ : I_15 → I_3 × I_5` is injective:
two residues `a, a' ∈ {0, …, 14}` with `a % 3 = a' % 3` and `a % 5 = a' % 5` are equal. -/
theorem pairMap_injective_three_five : Function.Injective pairMap3_5_restricted :=
  sorry

/-- For the moduli `n₁ = 3`, `n₂ = 5`, the source's observation "the pairs `(a mod 3, a mod 5)` range over all
pairs `(a₁, a₂) ∈ I_3 × I_5`". The range-restricted reduction map `τ : I_15 → I_3 × I_5`
is surjective: every residue pair is realized by some `a ∈ {0, …, 14}`. -/
theorem pairMap_surjective_three_five : Function.Surjective pairMap3_5_restricted :=
  sorry

/-- Example 2.4.1: the main source-facing assertion. As `a` ranges from `0` to `14`, the pairs
`(a mod 3, a mod 5)` range over all pairs `(a₁, a₂) ∈ I_3 × I_5` with every pair hit exactly once;
equivalently the reduction map `τ : I_15 → I_3 × I_5` is a bijection. This is the `n₁ = 3`,
`n₂ = 5` instance of the "more concrete" bijectivity reading of the chapter's Theorem 2.4.1. -/
theorem pairMap_bijective_three_five : Function.Bijective pairMap3_5_restricted :=
  sorry

/-- Uniqueness in the congruence language of the chapter: two natural numbers have
the same pair of residues modulo `3` and `5` exactly when they are congruent modulo the product
`3 · 5 = 15`. This is the form in which `Nat.modEq_and_modEq_iff_modEq_mul` and the uniqueness
clause `crtSolution_unique_modEq` of Theorem 2.4.1 apply. -/
theorem pairMap_modEq_iff {a a' : ℕ} : pairMap a = pairMap a' ↔ a ≡ a' [MOD 3 * 5] :=
  sorry

/-- The source's table recorded as a list of value pairs: the pairs
`(a % 3, a % 5)` for `a = 0, 1, …, 14` in order, namely `(0,0)`, `(1,1)`, `(2,2)`,
`(0,3)`, `(1,4)`, `(2,0)`, `(0,1)`, `(1,2)`, `(2,3)`, `(0,4)`, `(1,0)`, `(2,1)`, `(0,2)`,
`(1,3)`, `(2,4)`. -/
theorem pairMap_value_tuples :
    (List.ofFn fun a : Fin 15 ↦ pairMap3_5_restricted ⟨a.1, a.2⟩) =
      [((0, 0) : Fin 3 × Fin 5), (1, 1), (2, 2), (0, 3), (1, 4), (2, 0), (0, 1), (1, 2), (2, 3),
        (0, 4), (1, 0), (2, 1), (0, 2), (1, 3), (2, 4)] :=
  sorry

end CRTPair

-- Canonical owners underlying this worked example: the chapter's Chinese remainder theorem surface
-- over the integers, the finite-family producer with its range bound, and the congruence and
-- bijectivity vocabulary used above.
#check CRT.IsCRTSolution
#check CRT.isCRTSolution_iff_pairwiseCoprime
#check CRT.exists_crtSolution
#check CRT.crtSolution_unique_modEq
#check CRT.crtSolution_modEq_chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check Nat.modEq_and_modEq_iff_modEq_mul
#check Function.Bijective
#check CRTPair.pairMap
#check CRTPair.pairMap3
#check CRTPair.pairMap5
#check CRTPair.pairMap3_5_restricted
#check CRTPair.pairMap_bijective_three_five
#check CRTPair.pairMap_modEq_iff

end
