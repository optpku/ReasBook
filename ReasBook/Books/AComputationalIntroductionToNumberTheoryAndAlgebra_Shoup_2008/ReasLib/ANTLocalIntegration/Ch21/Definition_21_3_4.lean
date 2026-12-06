/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_3_1_PowAction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Assumption_21_3_4

/-!
# Definition 21.3.4 — the exponent set `C(α)`

Shoup, Section 21.3, defines for `α ∈ E` the set

  `C(α) := {k ∈ Z^(r) : σ_k(α) = α^k}`,

where `E = Z_p[X] / (X^r - 1)`, `Z^(r) = PowAction.PosZ r` is the set of
positive integers
coprime to `r`, and `σ_k` is the `Z_p`-algebra endomorphism of `E` sending `ξ = [X]` to `ξ^k`.

The source set is owned as concrete data by
`PowAction.C σ r α = {k | k ∈ PosZ r ∧ σ k α = α ^ k}`
in the directly importable module `Ch21.Notation_21_3_1_PowAction`, with companions
`PowAction.C_def`, `PowAction.mem_C_iff` and the bridge `PowAction.C_eq` to the coprime-only core
`PowAction.exponentLocus`. This file records that canonical reading and adds the AKS
specialization: the concrete endomorphisms of `E = S.QuotientRing` are `S.sigma k`, so the
source set for `α ∈ S.QuotientRing` is
`S.powExponents α = PowAction.C (fun k ↦ (S.sigma k).toRingHom) S.r α`.
-/

open PowAction

public section

/-! Definition 21.3.4: the generic source set-builder is the existing canonical owner
`PowAction.C σ r α = {k | k ∈ PosZ r ∧ σ k α = α ^ k}`. -/
#check @PowAction.C

/- Definition 21.3.4: unfolding of the generic set-builder,
`C σ r α = {k | k ∈ PosZ r ∧ σ k α = α ^ k}`. -/
#check @PowAction.C_def

/- Definition 21.3.4: membership reading `k ∈ C σ r α ↔ 0 < k ∧ r.Coprime k ∧ σ k α = α ^ k`,
i.e. `k ∈ Z^(r)` together with the power equation `σ_k(α) = α^k`. -/
#check @PowAction.mem_C_iff

/- Definition 21.3.4: `C σ r α = exponentLocus σ r α ∩ PosZ r`, viewing the source set inside
the coprime-only exponent locus. -/
#check @PowAction.C_eq

namespace AKSSetup

/-- Definition 21.3.4 in the AKS ring `E = Z_p[X] / (X^r - 1)`:
`C(α) := {k ∈ Z^(r) : σ_k(α) = α^k}` for `α ∈ S.QuotientRing`, with `σ_k` realised by the AKS
endomorphisms `S.sigma k` and `Z^(r) = PowAction.PosZ S.r`. -/
abbrev powExponents (S : AKSSetup) (α : S.QuotientRing) : Set ℕ :=
  PowAction.C (fun k ↦ (S.sigma k).toRingHom) S.r α

/-- Unfolding specification of `AKSSetup.powExponents`: the AKS set `C(α)` is the set-builder
`{k | k ∈ PowAction.PosZ S.r ∧ S.sigma k α = α ^ k}`. -/
theorem powExponents_def (S : AKSSetup) (α : S.QuotientRing) :
    S.powExponents α =
      {k | k ∈ PowAction.PosZ S.r ∧ S.sigma k α = α ^ k} := sorry

/-- Definition 21.3.4 for the AKS ring `E = Z_p[X] / (X^r - 1)`:
`k ∈ S.powExponents α` exactly when `0 < k`, `k` is coprime to `S.r`, and
`S.sigma k α = α ^ k`. -/
theorem mem_powExponents_iff (S : AKSSetup) (α : S.QuotientRing) (k : ℕ) :
    k ∈ S.powExponents α ↔ 0 < k ∧ S.r.Coprime k ∧ S.sigma k α = α ^ k := sorry

end AKSSetup

end
