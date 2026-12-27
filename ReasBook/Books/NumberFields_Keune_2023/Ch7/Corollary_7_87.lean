/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Exercise_4_153_Splitting
public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Corollary 7.51 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

universe u v w

namespace Ideal

variable {R : Type u} {K : Type v} {L : Type w} [CommRing R] [IsDedekindDomain R]
  [Ring.HasFiniteQuotients R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] [IsGalois K L]

/-- A subgroup whose conjugates fix a field also fixes its normal closure. -/
private theorem subgroup_le_fixing_normalClosure (F : IntermediateField K L)
    (I : Subgroup Gal(L/K))
    (h : ∀ σ : Gal(L/K), I.map (MulAut.conj σ).toMonoidHom ≤ F.fixingSubgroup) :
    I ≤ (IntermediateField.normalClosure K F L).fixingSubgroup := by
  apply (IntermediateField.le_iff_le _ _).mp
  rw [IntermediateField.normalClosure_def'', iSup_le_iff]
  intro σ y hy
  obtain ⟨x,hx,rfl⟩ := (IntermediateField.mem_map F).mp hy
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  have hconj : (σ⁻¹ * g * σ) ∈ I.map (MulAut.conj σ⁻¹).toMonoidHom := by
    refine ⟨g,hg,?_⟩
    simp
  have hx' := (IntermediateField.mem_fixingSubgroup_iff _ _).mp (h σ⁻¹ hconj) x hx
  apply σ.symm.injective
  change (σ⁻¹ * g * σ) x = σ.symm (σ x)
  rw [σ.symm_apply_apply]
  exact hx'

private theorem inertia_map_conj_le {B : Type*} [CommRing B] {G : Type*} [Group G]
    [MulSemiringAction G B] (q : Ideal B) (σ : G) :
    (q.inertia G).map (MulAut.conj σ).toMonoidHom ≤ (σ • q).inertia G := by
  rintro _ ⟨g,hg,rfl⟩
  intro x
  have h' := Ideal.smul_mem_pointwise_smul σ _ q (hg (σ⁻¹ • x))
  simpa [smul_sub, mul_smul, MulAut.conj_apply] using h'

private theorem all_inertia_le_normalClosure_fixing {p : Ideal R} (F : IntermediateField K L)
    (h : ∀ q ∈ p.primesOver (integralClosure R L), q.inertia Gal(L/K) ≤ F.fixingSubgroup) :
    ∀ q ∈ p.primesOver (integralClosure R L), q.inertia Gal(L/K) ≤
      (IntermediateField.normalClosure K F L).fixingSubgroup := by
  intro q hq
  haveI := hq.1
  haveI := hq.2
  apply subgroup_le_fixing_normalClosure
  intro σ
  exact (inertia_map_conj_le q σ).trans (h (σ • q) ⟨inferInstance,inferInstance⟩)

private theorem all_stabilizer_le_normalClosure_fixing {p : Ideal R} (F : IntermediateField K L)
    (h : ∀ q ∈ p.primesOver (integralClosure R L),
      MulAction.stabilizer Gal(L/K) q ≤ F.fixingSubgroup) :
    ∀ q ∈ p.primesOver (integralClosure R L), MulAction.stabilizer Gal(L/K) q ≤
      (IntermediateField.normalClosure K F L).fixingSubgroup := by
  intro q hq
  haveI := hq.1
  haveI := hq.2
  apply subgroup_le_fixing_normalClosure
  intro σ
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact h (σ • q) ⟨inferInstance,inferInstance⟩

theorem not_isRamified_iff_of_isNormalClosure (K' : IntermediateField K L) [IsNormalClosure K K' L]
    {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) :
    ¬ IsRamified p K' ↔ ¬ IsRamified p (⊤ : IntermediateField K L) :=
  by
    have hf (F : IntermediateField K L) :
        ¬ IsRamified p F ↔ ∀ q ∈ p.primesOver (integralClosure R L),
          q.inertia Gal(L/K) ≤ F.fixingSubgroup := by
      unfold IsRamified
      push Not
      exact primesOver_unramified_iff_inertia_le_fixingSubgroup hp F
    rw [hf,hf]
    constructor
    · intro h
      have h' := all_inertia_le_normalClosure_fixing K' h
      rwa [(Algebra.IsAlgebraic.isNormalClosure_iff.mp (inferInstance : IsNormalClosure K K' L)).2] at h'
    · intro h q hq
      exact (h q hq).trans (IntermediateField.fixingSubgroup_antitone le_top)

theorem splitsCompletely_iff_of_isNormalClosure (K' : IntermediateField K L)
    [IsNormalClosure K K' L] {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) :
    SplitsCompletely p K' ↔ SplitsCompletely p (⊤ : IntermediateField K L) :=
  by
    rw [splitsCompletely_def, splitsCompletely_def,
      primesOver_split_iff_stabilizer_le_fixingSubgroup (S := integralClosure R L) hp,
      primesOver_split_iff_stabilizer_le_fixingSubgroup (S := integralClosure R L) hp]
    constructor
    · intro h
      have h' := all_stabilizer_le_normalClosure_fixing K' h
      rwa [(Algebra.IsAlgebraic.isNormalClosure_iff.mp (inferInstance : IsNormalClosure K K' L)).2] at h'
    · intro h q hq
      exact (h q hq).trans (IntermediateField.fixingSubgroup_antitone le_top)

theorem isRamified_iff_of_isNormalClosure (K' : IntermediateField K L) [IsNormalClosure K K' L]
    {p : Ideal R} [p.IsMaximal] (hp : p ≠ ⊥) :
    IsRamified p K' ↔ IsRamified p (⊤ : IntermediateField K L) :=
  by
    simpa only [not_iff_not] using not_isRamified_iff_of_isNormalClosure K' hp

end Ideal
