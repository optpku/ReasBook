/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.UniformRing

@[expose] public noncomputable section
universe u v
open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain IntermediateField Topology Filter Module
namespace LocalField.NFGlobalize
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2400000 in
/-- Extend the rational embedding by uniform continuity, then use local
compactness to obtain finite dimension over the p-adic base. -/
lemma padic_base (F : Type u) [NormedField F] [CharZero F] [IsUltrametricDist F]
    [LocallyCompactSpace F] [CompleteSpace F] (n : ℕ) (hn : n ≠ 0) (hs : ‖(n : F)‖ < 1) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (a : Algebra ℚ_[p] F),
      letI := a
      ContinuousSMul ℚ_[p] F ∧ FiniteDimensional ℚ_[p] F := by
  let w : AbsoluteValue ℚ ℝ :=
    { toFun := fun r => ‖(r : F)‖
      map_mul' := fun x y => by rw [Rat.cast_mul,norm_mul]
      nonneg' := fun _ => norm_nonneg _
      eq_zero' := fun x => by rw [norm_eq_zero,Rat.cast_eq_zero]
      add_le' := fun x y => by rw [Rat.cast_add]; exact norm_add_le _ _ }
  have hw : w.IsNontrivial := by
    refine ⟨(n : ℚ),Nat.cast_ne_zero.mpr hn,?_⟩
    change ‖((n : ℚ) : F)‖ ≠ 1
    rw [Rat.cast_natCast]; exact hs.ne
  have hb (k : ℕ) : w k ≤ 1 := by
    change ‖((k : ℚ) : F)‖ ≤ 1
    rw [Rat.cast_natCast]
    exact IsUltrametricDist.norm_natCast_le_one F _
  obtain ⟨p,⟨hp,h⟩,_⟩ := Rat.AbsoluteValue.equiv_padic_of_bounded hw hb
  let v := Rat.AbsoluteValue.padic p
  let i : WithAbs v →+* ℚ_[p] := (algebraMap ℚ ℚ_[p]).comp (WithAbs.equiv v).toRingHom
  let j : WithAbs w →+* F := (algebraMap ℚ F).comp (WithAbs.equiv w).toRingHom
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm _ fun x =>
    Padic.eq_padicNorm (WithAbs.equiv v x)
  have hj : Isometry j := AddMonoidHomClass.isometry_of_norm _ fun x => rfl
  have hd : DenseRange i := by
    apply (Padic.denseRange_ratCast p).mono
    rintro _ ⟨r,rfl⟩
    exact ⟨(WithAbs.equiv v).symm r,rfl⟩
  have hu : IsUniformInducing (WithAbs.congr v w (RingEquiv.refl ℚ)) :=
    AddMonoidHom.isUniformInducing_of_isInducing h.symm.isEmbedding_equivWithAbs.isInducing
  let l := j.comp (WithAbs.congr v w (RingEquiv.refl ℚ)).toRingHom
  have hl : IsUniformInducing l := hj.isUniformInducing.comp hu
  let f : ℚ_[p] →+* F := IsDenseInducing.extendRingHom hi.isUniformInducing hd hl.uniformContinuous
  have hf : IsUniformInducing f :=
    (hi.isUniformInducing.isDenseInducing hd).isUniformInducing_extend hi.isUniformInducing hl
  letI := f.toAlgebra
  letI : ContinuousSMul ℚ_[p] F := ⟨by
    simp only [Algebra.smul_def]
    exact (hf.uniformContinuous.continuous.comp continuous_fst).mul continuous_snd⟩
  exact ⟨p,hp,f.toAlgebra,inferInstance,FiniteDimensional.of_locallyCompactSpace ℚ_[p]⟩

end LocalField.NFGlobalize
