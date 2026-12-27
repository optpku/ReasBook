/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_77
public import NumberFields_Keune_2023.Ch15.Theorem_15_78_LocalArtin
public import NumberFields_Keune_2023.Ch15.Theorem_15_78_Norm

/-! # Theorem 15.48 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField IsMulCommutative nonZeroDivisors
open IsDedekindDomain

universe u

namespace NumberField

def heightOnePrimeToPrimesOver {K : Type u} [Field K] [NumberField K]
    {L : Type u} [Field L] [NumberField L] [Algebra K L] (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔮 : HeightOneSpectrum (𝓞 L)) [𝔮.asIdeal.LiesOver 𝔭.asIdeal] :
    𝔭.asIdeal.primesOver (𝓞 L) :=
  ⟨𝔮.asIdeal, ⟨(show 𝔮.asIdeal.IsPrime from inferInstance),
    (show 𝔮.asIdeal.LiesOver 𝔭.asIdeal from inferInstance)⟩⟩

variable {K : Type u} [Field K] [NumberField K]

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L] {𝔭 : HeightOneSpectrum (𝓞 K)}
  {𝔮 : HeightOneSpectrum (𝓞 L)} [h𝔮 : 𝔮.asIdeal.LiesOver 𝔭.asIdeal]
  [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
  [ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
  [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)]

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
theorem ker_of_isFiniteArtinAt (θ : (𝔭.adicCompletion K)ˣ →* Gal(L/K))
    (hθ : Modulus.IsFiniteArtinAt 𝔭 θ) :
    θ.ker = Algebra.normGroup (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
  letI := Modulus.NFLocalRay.local_finite 𝔭 𝔮
  letI := HeightOneSpectrum.isGalois_adicCompletion_of_dense (K := K) (L := L) 𝔭 𝔮
  obtain ⟨e,_⟩ := HeightOneSpectrum.exists_galoisEquiv_decompositionGroup 𝔭 𝔮
  letI : IsAbelianGalois (𝔭.adicCompletion K) (𝔮.adicCompletion L) :=
    { is_comm.comm x y := e.injective (by rw [map_mul,map_mul,mul_comm]) }
  have hi := NFIndex.norm_kernel 𝔭 𝔮 θ hθ
  have h := Subgroup.relIndex_mul_index hi
  have hc : (Algebra.normGroup (𝔭.adicCompletion K) (𝔮.adicCompletion L)).index =
      Module.finrank (𝔭.adicCompletion K) (𝔮.adicCompletion L) :=
    localNormSubgroup_index_eq_finrank 𝔭 ⟨𝔮,inferInstance,h𝔮⟩
  rw [NFIndex.index_ker 𝔭 𝔮 θ hθ,hc,mul_eq_right₀ (ne_of_gt Module.finrank_pos)] at h
  exact le_antisymm (Subgroup.relIndex_eq_one.mp h) hi

theorem ker_localArtinMap_eq_localNormSubgroup (A : FiniteArtinSymbol K L 𝔭) :
    /- Ker(ϑ_𝔭^(L)) = N_𝔭^𝔮(L_𝔮^*) -/
    MonoidHom.ker (localArtinMap A (heightOnePrimeToPrimesOver 𝔭 𝔮)) =
      localNormSubgroup 𝔭
        ⟨𝔮, ⟨inferInstance, h𝔮⟩⟩ :=
  by
    rw [ker_localArtinMap_eq_ker]
    exact ker_of_isFiniteArtinAt (𝔮 := 𝔮) A.toFun A.isArtin

end NumberField
