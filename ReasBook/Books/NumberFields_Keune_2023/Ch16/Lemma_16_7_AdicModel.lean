/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_7_DenseModel
public import NumberFields_Keune_2023.Ch10.Proposition_10_25
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

@[expose] public noncomputable section
universe u v
open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain IntermediateField Topology Filter Module
namespace LocalField.NFGlobalize
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2400000 in
/-- Keep both the embedding into the given field and the characterization
of its finite prime. They are needed when passing to the fixed subfield. -/
lemma complete_at {p : ℕ} [Fact p.Prime] {F : Type u} [NormedField F]
    [NormedAlgebra ℚ_[p] F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    {K : Type v} [Field K] [NumberField K] (j₀ : K →ₐ[ℚ] F)
    {β : F} (hb : ℚ_[p]⟮β⟯ = ⊤) (hβ : β ∈ j₀.fieldRange) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (e : q.adicCompletion K ≃+* F),
      IsUniformInducing e ∧
      (∀ x : K, e (algebraMap K (q.adicCompletion K) x) = j₀ x) ∧
      ∀ a : 𝓞 K, a ∈ q.asIdeal ↔ ‖j₀ (a : K)‖ < 1 := by
  have hdense := dense j₀ hb hβ
  let w : AbsoluteValue K ℝ :=
    { toFun := fun x => ‖j₀ x‖
      map_mul' := fun x y => by rw [map_mul,norm_mul]
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by rw [norm_eq_zero,map_eq_zero]
      add_le' := fun x y => by rw [map_add];exact norm_add_le _ _ }
  have hpnorm : w (p : K) < 1 := by
    change ‖j₀ (p : K)‖ < 1
    rw [map_natCast,← map_natCast (algebraMap ℚ_[p] F) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hw : w.IsNonarchimedean := by
    refine ⟨⟨(p : K),Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero,hpnorm.ne⟩,?_⟩
    intro n
    have hna : _root_.IsNonarchimedean w := by
      intro x y
      change ‖j₀ (x+y)‖ ≤ max ‖j₀ x‖ ‖j₀ y‖
      rw [map_add]
      exact IsUltrametricDist.norm_add_le_max _ _
    exact hna.apply_intCast_le_one
  obtain ⟨q,hq⟩ := AbsoluteValue.exists_isEquiv_adicAbv_of_isNonarchimedean hw
  let v : AbsoluteValue K ℝ := q.adicAbv (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal q)
  have hq' : w.IsEquiv v := hq
  let D := q.adicCompletion K
  let ι : WithAbs v →+* D := (NumberField.FinitePlace.embedding q).comp (WithAbs.equiv v).toRingHom
  let i : WithAbs w →+* F := j₀.toRingHom.comp (WithAbs.equiv w).toRingHom
  have hιiso : Isometry ι :=
    AddMonoidHomClass.isometry_of_norm _ fun x => NumberField.FinitePlace.norm_embedding q x.ofAbs
  have hiiso : Isometry i :=
    AddMonoidHomClass.isometry_of_norm _ fun x => rfl
  have hιdense : DenseRange ι := by
    apply (q.denseRange_algebraMap K).mono
    rintro x ⟨y, rfl⟩
    refine ⟨(WithAbs.equiv v).symm y, ?_⟩
    change NumberField.FinitePlace.embedding q y = algebraMap K D y
    rw [NumberField.FinitePlace.embedding_apply, HeightOneSpectrum.algebraMap_adicCompletion]
    rfl
  have hc : IsUniformInducing (WithAbs.congr v w (RingEquiv.refl K)) :=
    AddMonoidHom.isUniformInducing_of_isInducing hq'.symm.isEmbedding_equivWithAbs.isInducing
  let j : WithAbs v →+* F := i.comp (WithAbs.congr v w (RingEquiv.refl K)).toRingHom
  have hj : IsUniformInducing j := hiiso.isUniformInducing.comp hc
  have hjdense : DenseRange j := by
    apply hdense.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨(WithAbs.equiv v).symm x,rfl⟩
  let f : D →+* F := IsDenseInducing.extendRingHom hιiso.isUniformInducing hιdense hj.uniformContinuous
  have hf : IsUniformInducing f :=
    (hιiso.isUniformInducing.isDenseInducing hιdense).isUniformInducing_extend
      hιiso.isUniformInducing hj
  have hfι (x : WithAbs v) : f (ι x) = j x :=
    (hιiso.isUniformInducing.isDenseInducing hιdense).extend_eq hj.uniformContinuous.continuous x
  have hf_surj : Function.Surjective f := by
    have hd : DenseRange f := hjdense.mono (by
      rintro x ⟨y, rfl⟩
      exact ⟨ι y, hfι y⟩)
    exact Set.range_eq_univ.mp (hf.isComplete_range.isClosed.closure_eq ▸ hd.closure_range)
  let e : D ≃+* F := RingEquiv.ofBijective f ⟨f.injective, hf_surj⟩

  refine ⟨q,e,hf,?_,?_⟩
  · intro x
    have he : ι ((WithAbs.equiv v).symm x) = algebraMap K D x := by
      change NumberField.FinitePlace.embedding q x = algebraMap K D x
      rw [NumberField.FinitePlace.embedding_apply,HeightOneSpectrum.algebraMap_adicCompletion]
      rfl
    exact (congrArg f he.symm).trans (hfι _)
  · intro a
    exact (q.adicAbv_coe_lt_one_iff (K := K)
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal q) a).symm.trans hq'.lt_one_iff.symm

end LocalField.NFGlobalize
