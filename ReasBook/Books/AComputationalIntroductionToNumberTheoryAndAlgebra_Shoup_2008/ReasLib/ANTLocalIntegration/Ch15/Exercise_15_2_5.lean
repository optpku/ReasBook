/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_2_5_StageTwo
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1_DiscreteLog

/-!
# Exercise 15.2.5: Stage-2 coefficients of Algorithm SEDL and the discrete logarithm

Shoup, §15.2 *An algorithm for discrete logarithms*, Exercise 15.2.5. Given the `k + 1` Stage-1
relations (15.2) of Proposition 15.2.2 and Gaussian-elimination coefficients `c`, the assembled
Stage-2 data are `r := ∑ i, c i * (S.rel i).r`, `s := ∑ i, c i * (S.rel i).s`,
`δ := ∏ i, (S.rel i).δ ^ (c i)`, and `e j := ∑ i, c i * (S.rel i).exp j`, with
`γ ^ r * α ^ s * δ = ∏ j, π (P.primes j) ^ (e j)`. The assembled data owner `SedlStageTwo`
lives in `Ch15/Exercise_15_2_5_StageTwo.lean`.

When each exponent `e j` is a multiple of `q` and `H = (powMonoidHom q).range`, the shift `δ` and
every `πⱼ ^ (e j)` lie in `H`, hence `γ ^ r * α ^ s ∈ H`. Since
`γ ^ r * α ^ s ∈ G = zpowers γ` as well and `G` and `H` intersect trivially, it follows that
`γ ^ r * α ^ s = 1`. If moreover
`s ≢ 0 (mod q)`, with `s' := (s : ZMod q)⁻¹` the residue inverse modulo `q`, then
`α = γ ^ (-r s')`, so `-r s' mod q` is the discrete logarithm of `α` to the base `γ`
(congruence modulo `q`, with `Ch10.discreteLog` the canonical integer form). If `s ≡ 0 (mod q)`
there is no inverse of `s` modulo `q` and the algorithm reports failure; since `q` is prime, this
is equivalent to `s` having zero residue in `ZMod q`.

The source index `i = 1, …, k + 1` is `i : Fin (P.k + 1)`. Congruences modulo `q` are stated in
the canonical residue ring `ZMod q`; the source's integer lift `s'` is the least nonnegative
representative `((s : ZMod q)⁻¹).val`.
-/


open Finset

public section

namespace Ch15

variable {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
  {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}

/-- The computed inverse of `s` modulo `q`, as the least nonnegative integer representative
`s' := ((D.s : ZMod q)⁻¹).val` of the inverse of `s` in `ZMod q`; this is the source's `s'` in
the successful case of Algorithm SEDL. -/
noncomputable def sedlSuccessLogResidue (q : ℕ) (D : SedlStageTwo p γ α H P π S) : ℕ :=
  ((D.s : ZMod q)⁻¹).val

/-- The computed residue `s'` of `D` is `((D.s : ZMod q)⁻¹).val`. -/
theorem sedlSuccessLogResidue_def (q : ℕ) (D : SedlStageTwo p γ α H P π S) :
    sedlSuccessLogResidue q D = ((D.s : ZMod q)⁻¹).val :=
  sorry

/-- The integer exponent `-r s'` produced in the successful case of Algorithm SEDL, where
`s' := ((D.s : ZMod q)⁻¹).val` is the least nonnegative representative of the inverse of `s`
modulo `q`. This is the computed discrete-log exponent, not an arbitrary exponent of `α`. -/
noncomputable def sedlSuccessLogExponent (q : ℕ) (D : SedlStageTwo p γ α H P π S) : ℤ :=
  -(D.r) * (sedlSuccessLogResidue q D : ℤ)

/-- The computed exponent of `D` is `-r * ((D.s : ZMod q)⁻¹).val`. -/
theorem sedlSuccessLogExponent_def (q : ℕ) (D : SedlStageTwo p γ α H P π S) :
    sedlSuccessLogExponent q D = -(D.r) * (sedlSuccessLogResidue q D : ℤ) :=
  sorry

/-- Exercise 15.2.5 (1): `γ ^ r * α ^ s ∈ H`. Indeed `δ ∈ H` and each `πⱼ ^ (e j) ∈ H`
because `e j` is a multiple of `q` and `H = (powMonoidHom q).range`, so the assembled relation
`γ ^ r * α ^ s * δ = ∏ j, πⱼ ^ (e j)` puts `γ ^ r * α ^ s` in `H`. -/
theorem sedlStageTwo_left_mem_H {q : ℕ} (D : SedlStageTwo p γ α H P π S)
    (hH : H = (powMonoidHom q).range) (he : ∀ j, (q : ℤ) ∣ D.e j) :
    γ ^ D.r * α ^ D.s ∈ H :=
  sorry

/-- Exercise 15.2.5 (1): `γ ^ r * α ^ s = 1`. With `α ∈ G = Subgroup.zpowers γ`, the left-hand
side lies in `G`; by `sedlStageTwo_left_mem_H` it also lies in `H`; and `G ∩ H = {1}` forces it to
be trivial. -/
theorem sedlStageTwo_left_eq_one {q : ℕ} (D : SedlStageTwo p γ α H P π S)
    (hα : α ∈ Subgroup.zpowers γ) (hH : H = (powMonoidHom q).range)
    (he : ∀ j, (q : ℤ) ∣ D.e j) (hdisj : Disjoint (Subgroup.zpowers γ) H) :
    γ ^ D.r * α ^ D.s = 1 :=
  sorry

/-- Exercise 15.2.5 (2): in the successful case `s ≢ 0 (mod q)` the source computes
`s' := s⁻¹ mod q` and obtains `α = γ ^ (-r s')`. Here `s' := sedlSuccessLogResidue q D` is the
least nonnegative representative of `(D.s : ZMod q)⁻¹`; the conclusion is the source's stated
equation. The key input is `r * s ≡ -1 (mod q)`, and the exponent `-r s'` is the source's
representative of `-r s⁻¹` modulo `q`; `hord : orderOf γ ∣ q` ties the exponent to the order
of `γ`, which is the side condition needed for this zpow equality. -/
theorem sedlStageTwo_success_residue {q : ℕ} (hq : q.Prime)
    (D : SedlStageTwo p γ α H P π S) (hord : orderOf γ = q)
    (hα : α ∈ Subgroup.zpowers γ)
    (hH : H = (powMonoidHom q).range) (he : ∀ j, (q : ℤ) ∣ D.e j)
    (hdisj : Disjoint (Subgroup.zpowers γ) H)
    (hs : (D.s : ZMod q) ≠ 0) :
    α = γ ^ sedlSuccessLogExponent q D :=
  sorry

/-- Exercise 15.2.5 (3): hence `-r s' mod q` is the discrete logarithm of `α` to the base `γ`,
stated with the canonical integer `Ch10.discreteLog`: that integer is congruent to the computed
exponent `sedlSuccessLogExponent q D = -r s'` modulo `q`. -/
theorem sedlStageTwo_success_modEq {q : ℕ} (hq : q.Prime)
    (D : SedlStageTwo p γ α H P π S) (hord : orderOf γ = q)
    (hα : α ∈ Subgroup.zpowers γ)
    (hH : H = (powMonoidHom q).range) (he : ∀ j, (q : ℤ) ∣ D.e j)
    (hdisj : Disjoint (Subgroup.zpowers γ) H)
    (hs : (D.s : ZMod q) ≠ 0) :
    (Ch10.discreteLog γ q (by rw [hord]) α hα : ℤ) ≡ sedlSuccessLogExponent q D [ZMOD q] :=
  sorry

/-- Exercise 15.2.5 (4): the unlucky case `s ≡ 0 (mod q)` is exactly the algebraic failure
condition: the residue of `s` is zero in `ZMod q`, i.e. `s` has no multiplicative inverse modulo
`q`, so the source's `s' := s⁻¹ mod q` does not exist and the algorithm reports failure. The
equivalence with non-invertibility uses that `q` is prime, so `ZMod q` is a field. -/
theorem sedlStageTwo_failure {q : ℕ} (hq : q.Prime) (D : SedlStageTwo p γ α H P π S) :
    D.s ≡ 0 [ZMOD q] ↔
      (D.s : ZMod q) = 0 ∧ ¬ ∃ t : ZMod q, (D.s : ZMod q) * t = 1 :=
  sorry

/-
Exercise 15.2.5 (owner): the reusable Stage-2 assembly owner `SedlStageTwo`, its canonical
constructor `sedlStageTwoOf`, and the assembled-membership fact `SedlStageTwo.left_mem_H`.
-/
#check SedlStageTwo
#check sedlStageTwoOf
#check SedlStageTwo.left_mem_H

end Ch15

end
