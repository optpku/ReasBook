/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Definition_12_30
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.GroupTheory.Index

/-! # Proposition 12.12 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Rep.FiniteCyclicGroup

section PeriodicComplex

-- Use the two cyclic differentials on a complex with two alternating degrees.
-- The long exact sequence of homology then gives the six maps in the source's hexagon.
private def herbrandShape : ComplexShape Bool where
  Rel i j := j = !i
  next_eq := by intro i j j' h h'; exact h.trans h'.symm
  prev_eq := by
    intro i i' j h h'
    cases i <;> cases i' <;> simp_all

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G]

private def herbrandD (A : Rep R G) (g : G) : Bool → Bool → (A ⟶ A)
  | false, true => applyAsHom A g - 𝟙 A
  | true, false => A.norm
  | _, _ => 0

private def herbrandRepComplex (A : Rep R G) (g : G) :
    HomologicalComplex (Rep R G) herbrandShape where
  X _ := A
  d := herbrandD A g
  shape := by
    intro i j hij
    cases i <;> cases j <;> simp_all [herbrandShape, herbrandD]
  d_comp_d' := by
    intro i j k _ _
    cases i <;> cases j <;> cases k <;>
      simp only [herbrandD, zero_comp, comp_zero]
    all_goals ext; simp [sub_hom, applyAsHom, norm]

private def herbrandRepFunctor (g : G) : Rep R G ⥤ HomologicalComplex (Rep R G) herbrandShape where
  obj A := herbrandRepComplex A g
  map f := {
    f _ := f
    comm' := by
      intro i j h
      cases i <;> cases j <;>
        simp [herbrandRepComplex, herbrandD, norm_comm, applyAsHom_comm] }
  map_id _ := rfl
  map_comp _ _ := rfl

private instance herbrandRepFunctor_preservesZeroMorphisms (g : G) :
    (herbrandRepFunctor (R := R) g).PreservesZeroMorphisms where
  map_zero := by intros; ext; rfl

private abbrev herbrandModuleFunctor (g : G) :
    Rep R G ⥤ HomologicalComplex (ModuleCat R) herbrandShape :=
  herbrandRepFunctor g ⋙ (forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex herbrandShape

private def herbrandModuleComplex (A : Rep R G) (g : G) :
    HomologicalComplex (ModuleCat R) herbrandShape :=
  (herbrandModuleFunctor g).obj A

private theorem herbrand_shortExact (S : ShortComplex (Rep R G)) (hS : S.ShortExact) (g : G) :
    (S.map (herbrandModuleFunctor g)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  change (S.map (forget₂ (Rep R G) (ModuleCat R))).ShortExact
  exact hS.map_of_exact (forget₂ _ _)

private def herbrandHomologyZeroIso (A : Rep R G) (g : G) :
    (herbrandModuleComplex A g).homology false ≅ (normHomCompSub A g).homology := by
  have h : herbrandShape.Rel true false := rfl
  have h' : herbrandShape.Rel false true := rfl
  let e := (HomologicalComplex.natIsoSc' (ModuleCat R) herbrandShape true false true
    (herbrandShape.prev_eq' h) (herbrandShape.next_eq' h')).app (herbrandModuleComplex A g)
  exact (ShortComplex.homologyFunctor (ModuleCat R)).mapIso e

private def herbrandHomologyOneIso (A : Rep R G) (g : G) :
    (herbrandModuleComplex A g).homology true ≅ (subCompNormHom A g).homology := by
  have h : herbrandShape.Rel false true := rfl
  have h' : herbrandShape.Rel true false := rfl
  let e := (HomologicalComplex.natIsoSc' (ModuleCat R) herbrandShape false true false
    (herbrandShape.prev_eq' h) (herbrandShape.next_eq' h')).app (herbrandModuleComplex A g)
  exact (ShortComplex.homologyFunctor (ModuleCat R)).mapIso e

private theorem card_exact_middle (S : ShortComplex (ModuleCat R)) (hS : S.Exact) :
    Nat.card S.X₂ = Nat.card (LinearMap.range S.f.hom) * Nat.card (LinearMap.range S.g.hom) := by
  have hc : Nat.card (LinearMap.ker S.g.hom) * Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom) =
      Nat.card S.X₂ := (LinearMap.ker S.g.hom).toAddSubgroup.card_mul_index
  rw [Nat.card_congr S.g.hom.quotKerEquivRange.toEquiv,
    ← S.moduleCat_exact_iff_range_eq_ker.mp hS] at hc
  exact hc.symm

private theorem finite_exact_middle (S : ShortComplex (ModuleCat R)) (hS : S.Exact)
    (h₁ : Finite S.X₁) (h₃ : Finite S.X₃) : Finite S.X₂ := by
  letI : Finite S.X₁ := h₁
  letI : Finite S.X₃ := h₃
  letI : Finite (LinearMap.range S.f.hom) :=
    Finite.of_surjective S.f.hom.rangeRestrict S.f.hom.surjective_rangeRestrict
  apply Nat.finite_of_card_ne_zero
  rw [card_exact_middle S hS]
  exact Nat.mul_pos Nat.card_pos Nat.card_pos |>.ne'

private def herbrandFinite (A : Rep R G) (g : G) : Prop :=
  Finite (subCompNormHom A g).homology ∧ Finite (normHomCompSub A g).homology

private theorem herbrandFinite_iff (A : Rep R G) (g : G) :
    herbrandFinite A g ↔ Finite ((herbrandModuleComplex A g).homology true) ∧
      Finite ((herbrandModuleComplex A g).homology false) := by
  let e₀ := (herbrandHomologyZeroIso A g).toLinearEquiv.toEquiv
  let e₁ := (herbrandHomologyOneIso A g).toLinearEquiv.toEquiv
  constructor
  · rintro ⟨h₁, h₀⟩
    letI := h₁
    letI := h₀
    exact ⟨Finite.of_injective e₁ e₁.injective, Finite.of_injective e₀ e₀.injective⟩
  · rintro ⟨h₁, h₀⟩
    letI := h₁
    letI := h₀
    exact ⟨Finite.of_injective e₁.symm e₁.symm.injective,
      Finite.of_injective e₀.symm e₀.symm.injective⟩

private theorem herbrandDegreeFacts (S : ShortComplex (Rep R G)) (hS : S.ShortExact) (g : G)
    (h :
      (herbrandFinite S.X₁ g ∧ herbrandFinite S.X₂ g) ∨
      (herbrandFinite S.X₁ g ∧ herbrandFinite S.X₃ g) ∨
      (herbrandFinite S.X₂ g ∧ herbrandFinite S.X₃ g)) :
    (herbrandFinite S.X₁ g ∧ herbrandFinite S.X₂ g ∧ herbrandFinite S.X₃ g) ∧
    Nat.card (subCompNormHom S.X₂ g).homology *
      Nat.card (normHomCompSub S.X₁ g).homology *
      Nat.card (normHomCompSub S.X₃ g).homology =
    Nat.card (normHomCompSub S.X₂ g).homology *
      Nat.card (subCompNormHom S.X₁ g).homology *
      Nat.card (subCompNormHom S.X₃ g).homology := by
  let D := S.map (herbrandModuleFunctor g)
  have hD : D.ShortExact := herbrand_shortExact S hS g
  have h₀ : herbrandShape.Rel false true := rfl
  have h₁ : herbrandShape.Rel true false := rfl
  have hA₀ := hD.homology_exact₁ true false h₁
  have hB₀ := hD.homology_exact₂ false
  have hC₀ := hD.homology_exact₃ false true h₀
  have hA₁ := hD.homology_exact₁ false true h₀
  have hB₁ := hD.homology_exact₂ true
  have hC₁ := hD.homology_exact₃ true false h₁
  refine ⟨?_, ?_⟩
  · simp only [herbrandFinite_iff] at h ⊢
    rcases h with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
    · exact ⟨hA, hB, finite_exact_middle _ hC₁ hB.1 hA.2,
        finite_exact_middle _ hC₀ hB.2 hA.1⟩
    · exact ⟨hA, ⟨finite_exact_middle _ hB₁ hA.1 hC.1,
        finite_exact_middle _ hB₀ hA.2 hC.2⟩, hC⟩
    · exact ⟨⟨finite_exact_middle _ hA₁ hC.2 hB.1,
        finite_exact_middle _ hA₀ hC.1 hB.2⟩, hB, hC⟩
  let c₀ (A : Rep R G) := Nat.card ((herbrandModuleComplex A g).homology false)
  let c₁ (A : Rep R G) := Nat.card ((herbrandModuleComplex A g).homology true)
  have hcard₀ (A : Rep R G) :
      c₀ A = Nat.card (normHomCompSub A g).homology :=
    Nat.card_congr (herbrandHomologyZeroIso A g).toLinearEquiv.toEquiv
  have hcard₁ (A : Rep R G) :
      c₁ A = Nat.card (subCompNormHom A g).homology :=
    Nat.card_congr (herbrandHomologyOneIso A g).toLinearEquiv.toEquiv
  rw [← hcard₁ S.X₂, ← hcard₀ S.X₁, ← hcard₀ S.X₃, ← hcard₀ S.X₂,
    ← hcard₁ S.X₁, ← hcard₁ S.X₃]
  have hca₀ := card_exact_middle _ hA₀
  have hcb₀ := card_exact_middle _ hB₀
  have hcc₀ := card_exact_middle _ hC₀
  have hca₁ := card_exact_middle _ hA₁
  have hcb₁ := card_exact_middle _ hB₁
  have hcc₁ := card_exact_middle _ hC₁
  change c₀ S.X₁ = _ at hca₀
  change c₀ S.X₂ = _ at hcb₀
  change c₀ S.X₃ = _ at hcc₀
  change c₁ S.X₁ = _ at hca₁
  change c₁ S.X₂ = _ at hcb₁
  change c₁ S.X₃ = _ at hcc₁
  rw [hca₀, hcb₀, hcc₀, hca₁, hcb₁, hcc₁]
  ring

end PeriodicComplex

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G] (S : ShortComplex (Rep R G)) (g : G)

private theorem fraction_identity_of_cross_product
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℕ) (ha : a₀ ≠ 0) (hb : b₀ ≠ 0) (hc : c₀ ≠ 0)
    (h : b₁ * a₀ * c₀ = b₀ * a₁ * c₁) :
    (b₁ : ℚ) / b₀ = ((a₁ : ℚ) / a₀) * ((c₁ : ℚ) / c₀) := by
  rw [div_mul_div_comm, div_eq_div_iff (Nat.cast_ne_zero.mpr hb)
    (mul_ne_zero (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hc))]
  simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun n : ℕ => (n : ℚ)) h

private theorem herbrandQuotient_card_formula (A : Rep R G) (g : G) :
    herbrandQuotient A g =
      (Nat.card (subCompNormHom A g).homology : ℚ) /
        (Nat.card (normHomCompSub A g).homology : ℚ) := rfl

set_option maxHeartbeats 450000 in
private theorem herbrand_of_two_defined (hS : S.ShortExact)
    (h : (IsDefinedHerbrandQuotient S.X₁ g ∧ IsDefinedHerbrandQuotient S.X₂ g) ∨
      (IsDefinedHerbrandQuotient S.X₁ g ∧ IsDefinedHerbrandQuotient S.X₃ g) ∨
      (IsDefinedHerbrandQuotient S.X₂ g ∧ IsDefinedHerbrandQuotient S.X₃ g)) :
    (IsDefinedHerbrandQuotient S.X₁ g ∧ IsDefinedHerbrandQuotient S.X₂ g ∧
      IsDefinedHerbrandQuotient S.X₃ g) ∧
    herbrandQuotient S.X₂ g = herbrandQuotient S.X₁ g * herbrandQuotient S.X₃ g := by
  obtain ⟨hfinite, hcard⟩ := herbrandDegreeFacts S hS g h
  refine ⟨hfinite, ?_⟩
  have hn (A : Rep R G) (ha : herbrandFinite A g) :
      Nat.card (normHomCompSub A g).homology ≠ 0 := by
    letI : Finite (normHomCompSub A g).homology := ha.2
    exact Nat.card_pos.ne'
  rw [herbrandQuotient_card_formula S.X₁ g, herbrandQuotient_card_formula S.X₂ g,
    herbrandQuotient_card_formula S.X₃ g]
  exact fraction_identity_of_cross_product _ _ _ _ _ _
    (hn _ hfinite.1) (hn _ hfinite.2.1) (hn _ hfinite.2.2) hcard

theorem isDefinedHerbrandQuotient_middle (hS : S.ShortExact)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hA : IsDefinedHerbrandQuotient S.X₁ g) (hC : IsDefinedHerbrandQuotient S.X₃ g) :
    IsDefinedHerbrandQuotient S.X₂ g := by
  exact (herbrand_of_two_defined S g hS (Or.inr (Or.inl ⟨hA, hC⟩))).1.2.1

theorem herbrandQuotient_mul (hS : S.ShortExact)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hA : IsDefinedHerbrandQuotient S.X₁ g) (hC : IsDefinedHerbrandQuotient S.X₃ g) :
    herbrandQuotient S.X₂ g = herbrandQuotient S.X₁ g * herbrandQuotient S.X₃ g := by
  exact (herbrand_of_two_defined S g hS (Or.inr (Or.inl ⟨hA, hC⟩))).2

theorem herbrandQuotient_isDefined_right_of_left_and_middle (hS : S.ShortExact)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hA : IsDefinedHerbrandQuotient S.X₁ g) (hB : IsDefinedHerbrandQuotient S.X₂ g) :
    IsDefinedHerbrandQuotient S.X₃ g := by
  exact (herbrand_of_two_defined S g hS (Or.inl ⟨hA, hB⟩)).1.2.2

theorem herbrandQuotient_isDefined_left_of_middle_and_right (hS : S.ShortExact)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hB : IsDefinedHerbrandQuotient S.X₂ g) (hC : IsDefinedHerbrandQuotient S.X₃ g) :
    IsDefinedHerbrandQuotient S.X₁ g := by
  exact (herbrand_of_two_defined S g hS (Or.inr (Or.inr ⟨hB, hC⟩))).1.1

theorem herbrandQuotient_mul_of_left_and_middle (hS : S.ShortExact)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hA : IsDefinedHerbrandQuotient S.X₁ g)
    (hB : IsDefinedHerbrandQuotient S.X₂ g) :
    IsDefinedHerbrandQuotient S.X₃ g ∧
      herbrandQuotient S.X₂ g = herbrandQuotient S.X₁ g * herbrandQuotient S.X₃ g := by
  obtain ⟨hf, hq⟩ := herbrand_of_two_defined S g hS (Or.inl ⟨hA, hB⟩)
  exact ⟨hf.2.2, hq⟩

theorem herbrandQuotient_mul_of_middle_and_right (hS : S.ShortExact)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hB : IsDefinedHerbrandQuotient S.X₂ g)
    (hC : IsDefinedHerbrandQuotient S.X₃ g) :
    IsDefinedHerbrandQuotient S.X₁ g ∧
      herbrandQuotient S.X₂ g = herbrandQuotient S.X₁ g * herbrandQuotient S.X₃ g := by
  obtain ⟨hf, hq⟩ := herbrand_of_two_defined S g hS (Or.inr (Or.inr ⟨hB, hC⟩))
  exact ⟨hf.1, hq⟩

end Rep.FiniteCyclicGroup
