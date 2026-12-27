/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_14_Submodel
public import NumberFields_Keune_2023.Ch15.Theorem_15_78
public import NumberFields_Keune_2023.Ch15.Proposition_15_75

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFNormOrder
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain NFGlobalize

open Modulus
set_option maxHeartbeats 2000000 in
lemma norm_transport {A B C D : Type*} [Field A] [Field B] [Field C] [Field D]
    [Algebra A B] [Algebra C D] (i : A ≃+* C) (j : B ≃+* D)
    (h : (algebraMap C D).comp i.toRingHom = j.toRingHom.comp (algebraMap A B)) (x : Aˣ) :
    x ∈ Algebra.normGroup A B ↔ Units.mapEquiv i.toMulEquiv x ∈ Algebra.normGroup C D := by
  let f := Units.mapEquiv i.toMulEquiv
  let g := Units.mapEquiv j.toMulEquiv
  let n := Units.map (Algebra.norm A : B →* A)
  let m := Units.map (Algebra.norm C : D →* C)
  have he (y : Bˣ) : f (n y) = m (g y) := by
    apply Units.ext
    change i (Algebra.norm A (y:B)) = Algebra.norm C (j y)
    rw [Algebra.norm_eq_of_equiv_equiv i j h,i.apply_symm_apply]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨g y,(he y).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := g.surjective z
    exact ⟨y,f.injective ((he y).trans hz)⟩

variable {F : Type u} {E : Type v} [NormedField F] [NormedField E] [CharZero F] [CharZero E]
    [NormedAlgebra F E]
variable {K L : Type v} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

set_option maxHeartbeats 2000000 in
/-- Transport the completed extension to the local fields. Continuity and
the scalar tower are deduced from the two completion identifications. -/
lemma compare_symbol (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] (i : p.adicCompletion K ≃+* F)
    (j : q.adicCompletion L ≃+* E) (hi : IsUniformInducing i) (hj : IsUniformInducing j)
    (hc : ∀ x : K, algebraMap F E (i (algebraMap K (p.adicCompletion K) x)) =
      j (algebraMap L (q.adicCompletion L) (algebraMap K L x)))
    (θ : (p.adicCompletion K)ˣ →* Gal(L/K)) (hθ : IsFiniteArtinAt p θ) :
    θ.ker.index = finrank F E ∧
      ∀ x, θ x = 1 ↔ Units.mapEquiv i.toMulEquiv x ∈ Algebra.normGroup F E := by
  let R := p.adicCompletion K
  let S := q.adicCompletion L
  let t := j.symm.toRingHom.comp ((algebraMap F E).comp i.toRingHom)
  letI : Algebra R S := t.toAlgebra
  have he (x : R) : algebraMap F E (i x) = j (algebraMap R S x) :=
    (j.apply_symm_apply _).symm
  have hm : (algebraMap F E).comp i.toRingHom = j.toRingHom.comp (algebraMap R S) :=
    RingHom.ext he
  letI : ContinuousSMul R S := continuousSMul_of_algebraMap _ _ (by
    apply hj.isInducing.continuous_iff.mpr
    have hh : j ∘ algebraMap R S = algebraMap F E ∘ i := funext fun x => (he x).symm
    rw [hh]
    exact (continuous_algebraMap F E).comp hi.uniformContinuous.continuous)
  letI : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun x => by
    apply j.injective
    rw [← he,hc,← IsScalarTower.algebraMap_apply K L S]
  refine ⟨(NFIndex.index_ker p q θ hθ).trans (Algebra.finrank_eq_of_equiv_equiv i j hm),?_⟩
  intro x
  rw [← MonoidHom.mem_ker,ker_of_isFiniteArtinAt (𝔮 := q) θ hθ]
  exact norm_transport i j hm x

end LocalField.NFNormOrder
