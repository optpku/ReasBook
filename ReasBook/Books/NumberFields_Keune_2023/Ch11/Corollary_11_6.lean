/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Corollary_11_6_Realization
import NumberFields_Keune_2023.Ch10.Proposition_10_25
import NumberFields_Keune_2023.Ch11.Proposition_11_5
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.UniformRing

/-! # Corollary 11.5 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IntermediateField IsDedekindDomain Topology

namespace Padic

theorem exists_numberField_adicCompletion_algEquiv (p : ℕ) [Fact p.Prime]
    {F : Type u} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    Nonempty (NumberFieldRealization p F) := by
  classical
  let P := ℚ_[p]
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap P F).injective
  letI : NormedField F := spectralNorm.normedField P F
  letI : NormedAlgebra P F := spectralNorm.normedAlgebra P F
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra P
  letI : CompleteSpace F := FiniteDimensional.complete P F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element P F
  obtain ⟨β, hβ, hβgen⟩ := exists_isAlgebraic_adjoin_eq p α
  have hβtop : P⟮β⟯ = ⊤ := hβgen.symm.trans hα
  let K := ℚ⟮β⟯
  letI : NumberField K :=
    { to_charZero := inferInstance
      to_finiteDimensional := adjoin.finiteDimensional hβ.isIntegral }
  let w := NormedField.toAbsoluteValue K
  have hpnorm : w (p : K) < 1 := by
    change ‖(p : F)‖ < 1
    rw [← map_natCast (algebraMap P F) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hw : w.IsNonarchimedean := by
    refine ⟨⟨(p : K), Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero, hpnorm.ne⟩, ?_⟩
    intro n
    have hna : _root_.IsNonarchimedean w := fun x y =>
      IsUltrametricDist.norm_add_le_max (x : F) (y : F)
    exact hna.apply_intCast_le_one
  obtain ⟨q, hq⟩ := AbsoluteValue.exists_isEquiv_adicAbv_of_isNonarchimedean hw
  let v : AbsoluteValue K ℝ := q.adicAbv (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal q)
  have hq' : w.IsEquiv v := hq
  have hpinq : (p : 𝓞 K) ∈ q.asIdeal := by
    apply (q.adicAbv_coe_lt_one_iff (K := (K : Type u))
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal q) (p : 𝓞 K)).mp
    exact hq'.lt_one_iff.mp hpnorm
  have hqover : q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    apply (Ideal.liesOver_iff _ _).mpr
    apply (Int.ideal_span_isMaximal_of_prime p).eq_of_le
      (Ideal.comap_isPrime _ q.asIdeal).ne_top
    exact Ideal.span_le.mpr (fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst x
      simpa using hpinq)
  let D := q.adicCompletion K
  let ι : WithAbs v →+* D := (NumberField.FinitePlace.embedding q).comp (WithAbs.equiv v).toRingHom
  let i : WithAbs w →+* F := K.val.toRingHom.comp (WithAbs.equiv w).toRingHom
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
    let T := K.toSubfield.topologicalClosure
    have hTrange : (T : Set F) = closure (Set.range j) := by
      change closure (K : Set F) = closure (Set.range j)
      congr 1
      ext x
      constructor
      · intro hx
        exact ⟨(WithAbs.equiv v).symm ⟨x, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ((WithAbs.equiv v) y).property
    have hP (x : P) : algebraMap P F x ∈ T := by
      refine (Padic.denseRange_ratCast p).induction_on
        (p := fun z : P => algebraMap P F z ∈ T) x ?_ ?_
      · exact K.toSubfield.isClosed_topologicalClosure.preimage (continuous_algebraMap P F)
      · intro r
        apply K.toSubfield.le_topologicalClosure
        change algebraMap P F (algebraMap ℚ P r) ∈ K
        rw [(algebraMap P F).map_rat_algebraMap]
        exact K.algebraMap_mem r
    let T' : IntermediateField P F := { T with algebraMap_mem' := hP }
    have hβmem : β ∈ T' := K.toSubfield.le_topologicalClosure (mem_adjoin_simple_self ℚ β)
    have hT : (⊤ : IntermediateField P F) ≤ T' := hβtop ▸ adjoin_simple_le_iff.mpr hβmem
    intro x
    rw [← hTrange]
    exact hT (show x ∈ (⊤ : IntermediateField P F) from trivial)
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
  have he : IsInducing e := hf.isInducing
  have heInv : Continuous e.symm := by
    apply he.continuous_iff.mpr
    have hid : (e ∘ e.symm : F → F) = id := funext e.apply_symm_apply
    rw [hid]
    exact continuous_id
  letI : Algebra P D := (e.symm.toRingHom.comp (algebraMap P F)).toAlgebra
  letI : IsScalarTower ℚ P D := IsScalarTower.of_algebraMap_eq (fun r => by
    apply e.injective
    rw [show e (algebraMap ℚ D r) = algebraMap ℚ F r from e.toRingHom.map_rat_algebraMap r]
    change _ = e (e.symm (algebraMap P F (algebraMap ℚ P r)))
    rw [e.apply_symm_apply, (algebraMap P F).map_rat_algebraMap])
  letI : ContinuousSMul P D := ⟨by
    have hc : Continuous (fun z : P × D => e.symm (z.1 • e z.2)) :=
      heInv.comp
        (continuous_fst.smul (he.continuous.comp continuous_snd))
    refine hc.congr (fun z => ?_)
    apply e.injective
    rw [e.apply_symm_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
    change _ = e (e.symm (algebraMap P F z.1)) * e z.2
    rw [e.apply_symm_apply]⟩
  let E : D ≃ₐ[P] F := AlgEquiv.ofRingEquiv (f := e) (fun x => e.apply_symm_apply (algebraMap P F x))
  exact ⟨{ K := K
           field := inferInstance
           isNumberField := inferInstance
           prime := q
           liesOver := hqover
           completionAlgebra := inferInstance
           completionTower := inferInstance
           completionContinuousSMul := inferInstance
           equiv := E }⟩

end Padic
