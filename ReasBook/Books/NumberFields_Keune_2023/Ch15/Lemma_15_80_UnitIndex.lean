/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Lemma_15_80_OrderNorm

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFUnram
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFIndex NFSplit MulAction Multiplicative
variable [FiniteDimensional K L]

variable [IsAbelianGalois K L] (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
  [q.asIdeal.LiesOver p.asIdeal]

set_option maxHeartbeats 1800000 in
lemma ram_iff : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal ↔ q.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  letI := p.isMaximal
  letI := q.isMaximal
  letI : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing _ _ K L
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  refine ⟨fun h => h.ramificationIdx_eq_one (show q.asIdeal.LiesOver p.asIdeal from inferInstance),?_⟩
  intro h
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro Q hQ hQp
  exact (Ideal.ramificationIdx_eq_of_isGaloisGroup p.asIdeal Q q.asIdeal Gal(L/K)).trans h

variable [Algebra (p.adicCompletion K) (q.adicCompletion L)]
  [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
  [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]

set_option maxHeartbeats 1800000 in
lemma units_index :
    (Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L) ⊔
      (p.adicCompletionIntegers K).units).index = q.asIdeal.inertiaDeg (𝓞 K) := by
  let H := Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L)
  have he : H.map (ord p) =
      (powMonoidHom (q.asIdeal.inertiaDeg (𝓞 K)) : Multiplicative ℤ →* Multiplicative ℤ).range := by
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨ord q a,(norm_order p q a).symm⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨a,rfl⟩ := surj_ord q v
      exact ⟨_,⟨a,rfl⟩,norm_order p q a⟩
  have h := congrArg Subgroup.index he
  rw [Subgroup.index_map,ker_ord,(ord p).range_eq_top_of_surjective (surj_ord p),
    Subgroup.index_top,mul_one,NFPower.index_Z] at h
  exact h

end NumberField.NFUnram
