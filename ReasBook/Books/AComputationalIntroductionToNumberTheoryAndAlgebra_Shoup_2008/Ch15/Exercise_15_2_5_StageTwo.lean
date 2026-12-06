/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_2_2_Assembled

/-!
# Stage-2 assembled data of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*, Exercise 15.2.5. This module owns the
reusable Stage-2 assembly of a Stage-1 relation family `S : SedlRelations p γ α H P π`: the
integer sums `r := ∑ i, c i * (S.rel i).r` and `s := ∑ i, c i * (S.rel i).s`, the exponent vector
`e j := ∑ i, c i * (S.rel i).exp j`, the shift `δ := ∏ i, (S.rel i).δ ^ (c i)`, and the assembled
identity `γ ^ r * α ^ s * δ = ∏ j, π (P.primes j) ^ (e j)`.

The labeled statements of Exercise 15.2.5 live in `Ch15/Exercise_15_2_5.lean`.
-/

open Finset

public section

namespace Ch15

variable {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
  {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}

/-- The Stage-2 assembled data of Algorithm SEDL for a chosen Stage-1 relation family `S` and
coefficients `c`: the combined data `sedlCombinedR`, `sedlCombinedS`, `sedlCombinedExponent`,
`sedlCombinedDelta` of Proposition 15.2.2. The coefficient vector is the only data field; every
sum `r`, `s`, `e`, and the shift `δ` is *defined* from it and the Stage-1 family, and only the
displayed vanishing relation is deferred. -/
structure SedlStageTwo (p : ℕ) (γ α : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ)
    (P : SedlPrimes p) (π : ℕ → (ZMod p)ˣ) (S : SedlRelations p γ α H P π) where
  /-- The Gaussian-elimination coefficients `cᵢ`, `i = 1, …, k + 1`. -/
  c : Fin (P.k + 1) → ℤ
  /-- The assembled displayed relation `γ ^ r * α ^ s * δ = ∏ j, π (P.primes j) ^ (e j)`. -/
  hrel : γ ^ (sedlCombinedR S.rel c) * α ^ (sedlCombinedS S.rel c) *
      sedlCombinedDelta S.rel c
      = ∏ j, π (P.primes j) ^ (sedlCombinedExponent S.rel c j)

/-- The combined exponent `r := ∑ i, c i * (S.rel i).r` of `γ`. -/
noncomputable def SedlStageTwo.r (D : SedlStageTwo p γ α H P π S) : ℤ :=
  sedlCombinedR S.rel D.c

/-- The combined exponent `s := ∑ i, c i * (S.rel i).s` of `α`. -/
noncomputable def SedlStageTwo.s (D : SedlStageTwo p γ α H P π S) : ℤ :=
  sedlCombinedS S.rel D.c

/-- The combined exponent vector `e j := ∑ i, c i * (S.rel i).exp j`. -/
noncomputable def SedlStageTwo.e (D : SedlStageTwo p γ α H P π S) (j : Fin P.k) : ℤ :=
  sedlCombinedExponent S.rel D.c j

/-- The combined shift `δ := ∏ i, (S.rel i).δ ^ (c i)`. -/
noncomputable def SedlStageTwo.delta (D : SedlStageTwo p γ α H P π S) : (ZMod p)ˣ :=
  sedlCombinedDelta S.rel D.c

/-- The Stage-2 assembly of a Stage-1 relation family: the coefficient sums of
`sedlCombinedR`, `sedlCombinedS`, `sedlCombinedExponent`, and the shift `sedlCombinedDelta`,
equipped with the assembled identity of Proposition 15.2.2. -/
noncomputable def sedlStageTwoOf (S : SedlRelations p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) : SedlStageTwo p γ α H P π S where
  c := c
  hrel := sedlCombined_relation S.rel c

/-- The coefficient vector of `sedlStageTwoOf S c` is `c`. -/
@[simp]
theorem sedlStageTwoOf_c (S : SedlRelations p γ α H P π) (c : Fin (P.k + 1) → ℤ) :
    (sedlStageTwoOf S c).c = c :=
  sorry

/-- The Stage-2 coefficient `r` of `sedlStageTwoOf S c` is `∑ i, c i * (S.rel i).r`. -/
theorem sedlStageTwoOf_r (S : SedlRelations p γ α H P π) (c : Fin (P.k + 1) → ℤ) :
    (sedlStageTwoOf S c).r = ∑ i, c i * (S.rel i).r :=
  sorry

/-- The Stage-2 coefficient `s` of `sedlStageTwoOf S c` is `∑ i, c i * (S.rel i).s`. -/
theorem sedlStageTwoOf_s (S : SedlRelations p γ α H P π) (c : Fin (P.k + 1) → ℤ) :
    (sedlStageTwoOf S c).s = ∑ i, c i * (S.rel i).s :=
  sorry

/-- The Stage-2 exponent vector of `sedlStageTwoOf S c` is `e j = ∑ i, c i * (S.rel i).exp j`. -/
theorem sedlStageTwoOf_e (S : SedlRelations p γ α H P π) (c : Fin (P.k + 1) → ℤ)
    (j : Fin P.k) :
    (sedlStageTwoOf S c).e j = ∑ i, c i * (S.rel i).exp j :=
  sorry

/-- The Stage-2 shift of `sedlStageTwoOf S c` is `δ = ∏ i, (S.rel i).δ ^ (c i)`. -/
theorem sedlStageTwoOf_delta (S : SedlRelations p γ α H P π) (c : Fin (P.k + 1) → ℤ) :
    (sedlStageTwoOf S c).delta = ∏ i, (S.rel i).δ ^ (c i) :=
  sorry

/-- The Stage-2 coefficient `r` of `D` is the sum `∑ i, D.c i * (S.rel i).r`. -/
theorem SedlStageTwo.r_eq (D : SedlStageTwo p γ α H P π S) :
    D.r = ∑ i, D.c i * (S.rel i).r :=
  sorry

/-- The Stage-2 coefficient `s` of `D` is the sum `∑ i, D.c i * (S.rel i).s`. -/
theorem SedlStageTwo.s_eq (D : SedlStageTwo p γ α H P π S) :
    D.s = ∑ i, D.c i * (S.rel i).s :=
  sorry

/-- The Stage-2 exponent vector of `D` is `∑ i, D.c i * (S.rel i).exp j`. -/
theorem SedlStageTwo.e_eq (D : SedlStageTwo p γ α H P π S) (j : Fin P.k) :
    D.e j = ∑ i, D.c i * (S.rel i).exp j :=
  sorry

/-- The Stage-2 shift of `D` is `∏ i, (S.rel i).δ ^ (D.c i)`. -/
theorem SedlStageTwo.delta_eq (D : SedlStageTwo p γ α H P π S) :
    D.delta = ∏ i, (S.rel i).δ ^ (D.c i) :=
  sorry

/-- The Stage-2 shift `δ := ∏ i, (S.rel i).δ ^ (c i)` lies in `H`, because each Stage-1 shift does
and `H` is a subgroup. -/
theorem SedlStageTwo.delta_mem_H (D : SedlStageTwo p γ α H P π S) :
    D.delta ∈ H :=
  sedlCombinedDelta_mem_H S.rel D.c

/-- The `j`-th assembled prime power `πⱼ ^ (e j)` lies in `H` when `e j` is a multiple of `q` and
`H = (powMonoidHom q).range`. -/
theorem SedlStageTwo.primePower_mem_H {q : ℕ} (D : SedlStageTwo p γ α H P π S)
    (hH : H = (powMonoidHom q).range) (j : Fin P.k) (hj : (q : ℤ) ∣ D.e j) :
    π (P.primes j) ^ (D.e j) ∈ H :=
  sorry

/-- From the assembled relation, `δ ∈ H`, and each `πⱼ ^ (e j) ∈ H`, the left-hand side
`γ ^ r * α ^ s` lies in `H`. -/
theorem SedlStageTwo.left_mem_H {q : ℕ} (D : SedlStageTwo p γ α H P π S)
    (hH : H = (powMonoidHom q).range) (he : ∀ j, (q : ℤ) ∣ D.e j) :
    γ ^ D.r * α ^ D.s ∈ H :=
  sorry

end Ch15

end
