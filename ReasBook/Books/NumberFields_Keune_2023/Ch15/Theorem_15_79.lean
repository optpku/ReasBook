/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_79_TransportRows

/-! # Theorem 15.49 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField Pointwise
open IsDedekindDomain MulAction
universe u

namespace NumberField
open NFSequence
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
/-- The local Artin maps identify the norm sequence with the inclusion and
restriction sequence of decomposition groups. Both rows are short exact. -/
theorem localArtin_normQuotient_shortExact
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (M : IntermediateField K L) (p : HeightOneSpectrum (𝓞 K))
    (r : HeightOneSpectrum (𝓞 M)) (q : HeightOneSpectrum (𝓞 L))
    [r.asIdeal.LiesOver p.asIdeal] [q.asIdeal.LiesOver p.asIdeal] [q.asIdeal.LiesOver r.asIdeal]
    [Algebra (p.adicCompletion K) (r.adicCompletion M)]
    [ContinuousSMul (p.adicCompletion K) (r.adicCompletion M)]
    [IsScalarTower K (p.adicCompletion K) (r.adicCompletion M)]
    [Algebra (r.adicCompletion M) (q.adicCompletion L)]
    [ContinuousSMul (r.adicCompletion M) (q.adicCompletion L)]
    [IsScalarTower M (r.adicCompletion M) (q.adicCompletion L)]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    (A : FiniteArtinSymbol M L r) (B : FiniteArtinSymbol K L p) (C : FiniteArtinSymbol K M p) :
    let U := Algebra.normGroup (r.adicCompletion M) (q.adicCompletion L)
    let V := Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L)
    let W := Algebra.normGroup (p.adicCompletion K) (r.adicCompletion M)
    let X := stabilizer Gal(L/M) q.asIdeal
    let Y := stabilizer Gal(L/K) q.asIdeal
    let Z := stabilizer Gal(M/K) r.asIdeal
    ∃ (f : ((r.adicCompletion M)ˣ ⧸ U) →* ((p.adicCompletion K)ˣ ⧸ V))
      (g : ((p.adicCompletion K)ˣ ⧸ V) →* ((p.adicCompletion K)ˣ ⧸ W))
      (i : X →* Y) (j : Y →* Z)
      (e₁ : ((r.adicCompletion M)ˣ ⧸ U) ≃* X)
      (e₂ : ((p.adicCompletion K)ˣ ⧸ V) ≃* Y)
      (e₃ : ((p.adicCompletion K)ˣ ⧸ W) ≃* Z),
      (∀ a, f (QuotientGroup.mk' U a) =
        QuotientGroup.mk' V (Units.map (Algebra.norm (p.adicCompletion K)) a)) ∧
      (∀ b, g (QuotientGroup.mk' V b) = QuotientGroup.mk' W b) ∧
      Function.Injective f ∧ f.range = g.ker ∧ Function.Surjective g ∧
      Function.Injective i ∧ i.range = j.ker ∧ Function.Surjective j ∧
      (∀ x, (i x).val = x.val.restrictScalars K) ∧
      (∀ y, (j y).val = AlgEquiv.restrictNormalHom M y.val) ∧
      (∀ a, (e₁ (QuotientGroup.mk' U a)).val = A.toFun a) ∧
      (∀ b, (e₂ (QuotientGroup.mk' V b)).val = B.toFun b) ∧
      (∀ b, (e₃ (QuotientGroup.mk' W b)).val = C.toFun b) ∧
      (∀ a, i (e₁ a) = e₂ (f a)) ∧ (∀ b, j (e₂ b) = e₃ (g b)) := by
  obtain ⟨hu,hv⟩ := compat M p r q A B C
  obtain ⟨f,g,hf,hg,hfi,hfg,hgs⟩ := quotients _ _ _ _ hu hv rfl
  obtain ⟨e₁,h₁⟩ := vertical r q A
  obtain ⟨e₂,h₂⟩ := vertical p q B
  obtain ⟨e₃,h₃⟩ := vertical p r C
  obtain ⟨i,j,hii,hij,hjs,hi,hj⟩ := transfer f g e₁ e₂ e₃ hfi hfg hgs
  refine ⟨f,g,i,j,e₁,e₂,e₃,hf,hg,hfi,hfg,hgs,hii,hij,hjs,?_,?_,h₁,h₂,h₃,hi,hj⟩
  · intro x
    obtain ⟨a,rfl⟩ := e₁.surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ a
    rw [hi,hf,h₂,h₁]
    exact (base M p r A B b).symm
  · intro y
    obtain ⟨a,rfl⟩ := e₂.surjective y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ a
    rw [hj,hg,h₃,h₂]
    exact (NFSequence.restrict M p B C b).symm

end NumberField
