/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_10_Drop

@[expose] public noncomputable section
open scoped NumberField
open NumberField IntermediateField NFUnique
set_option backward.isDefEq.respectTransparency false
namespace NFPrimary
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
abbrev Inside (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ)

variable (L : Type*) [Field L] [NumberField L]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
lemma extend_inside (F : IntermediateField ℚ L) (h : Inside F) :
    ∃ (n : ℕ) (_ : 0 < n) (A : IntermediateField ℚ (AlgebraicClosure L)),
      IsCyclotomicExtension {n} ℚ A ∧
      F.map (IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)) ≤ A := by
  obtain ⟨n,hn,⟨f⟩⟩ := h
  letI : NeZero n := ⟨hn.ne'⟩
  let E := CyclotomicField n ℚ
  letI : IsCyclotomicExtension {n} ℚ E := CyclotomicField.isCyclotomicExtension _ _
  letI : Algebra F E := f.toRingHom.toAlgebra
  letI : IsScalarTower ℚ F E := IsScalarTower.of_algHom f
  letI : Algebra F (AlgebraicClosure L) := ((algebraMap L (AlgebraicClosure L)).comp (algebraMap F L)).toAlgebra
  letI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let g : E →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  let j := g.toRingHom.toRatAlgHom
  refine ⟨n,hn,j.fieldRange,IsCyclotomicExtension.equiv {n} ℚ E j.equivFieldRange,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f ⟨x,hx⟩,g.commutes ⟨x,hx⟩⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
lemma combine (F B : IntermediateField ℚ L) (hs : F ⊔ B = ⊤)
    (hf : Inside F) (hb : Inside B) : Inside L := by
  obtain ⟨m,hm,A,ha,hsA⟩ := extend_inside L F hf
  obtain ⟨n,hn,C,hc,hsC⟩ := extend_inside L B hb
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let D := A ⊔ C
  letI : IsCyclotomicExtension {m.lcm n} ℚ D :=
    IntermediateField.isCyclotomicExtension_lcm_sup (n₁ := m) (n₂ := n) (K := ℚ) (L := AlgebraicClosure L) A C
  let j := IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)
  have hle : (⊤ : IntermediateField ℚ L).map j ≤ D := by
    rw [← hs,IntermediateField.map_sup]
    exact sup_le_sup hsA hsC
  have hp := Nat.lcm_pos hm hn
  letI : NeZero (m.lcm n) := ⟨hp.ne'⟩
  let g : L →ₐ[ℚ] D := j.codRestrict D.toSubalgebra (fun x => hle ⟨x, IntermediateField.mem_top, rfl⟩)
  let e := IsCyclotomicExtension.algEquiv {m.lcm n} ℚ D (CyclotomicField (m.lcm n) ℚ)
  exact ⟨_,hp,⟨e.toAlgHom.comp g⟩⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
lemma restrict_inside (K : Type*) [Field K] [NumberField K] (f : K →ₐ[ℚ] L)
    (h : Inside L) : Inside K := by
  obtain ⟨n,hn,⟨g⟩⟩ := h
  exact ⟨n,hn,⟨g.comp f⟩⟩
end NFPrimary
