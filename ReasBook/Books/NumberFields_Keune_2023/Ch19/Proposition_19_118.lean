/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Proposition_19_118_Comparison
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Topology.Category.Profinite.CofilteredLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Topology.Algebra.PontryaginDual

/-! # Proposition 19.87 · Keune, *Number Fields* -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace NumberField.PontryaginDual

variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  (F : Iᵒᵖ ⥤ ProfiniteAddGrp.{u}) [∀ i, Finite (F.obj i)]

/-- The image of the projection of a finite inverse system is already the
image of a single transition homomorphism to this stage. -/
theorem exists_stage_range_eq_limit_range (c : Cone F) (hc : IsLimit c) (j : Iᵒᵖ) :
    ∃ (k : Iᵒᵖ) (f : k ⟶ j), Set.range (F.map f) = Set.range (c.π.app j) := by
  classical
  let U := forget₂ ProfiniteAddGrp Profinite ⋙ forget Profinite
  let D := F ⋙ U
  haveI (i : Iᵒᵖ) : Finite (D.obj i) := inferInstanceAs (Finite (F.obj i))
  have hml := D.isMittagLeffler_of_exists_finite_range
    (fun i => ⟨i, 𝟙 i, Set.toFinite _⟩)
  obtain ⟨k, f, hf⟩ := D.isMittagLeffler_iff_eventualRange.mp hml j
  refine ⟨k, f, ?_⟩
  change Set.range (D.map f) = Set.range (c.π.app j)
  rw [← hf]
  apply Set.Subset.antisymm
  · intro x hx
    let P (i : Iᵒᵖ) (y : D.obj i) := ∀ g : i ⟶ j, D.map g y = x
    let B : Iᵒᵖ ⥤ Type u :=
      { obj := fun i => {y : D.obj i // P i y}
        map := fun {i l} g => TypeCat.ofHom (fun y => ⟨D.map g y.1, fun t =>
          (ConcreteCategory.congr_hom (D.map_comp g t).symm y.1).trans (y.2 (g ≫ t))⟩)
        map_id := fun i => by ext y; exact ConcreteCategory.congr_hom (D.map_id i) y.1
        map_comp := fun g t => by ext y; exact ConcreteCategory.congr_hom (D.map_comp g t) y.1 }
    haveI (i : Iᵒᵖ) : Finite (B.obj i) := inferInstanceAs (Finite {y : D.obj i // P i y})
    haveI (i : Iᵒᵖ) : Nonempty (B.obj i) := by
      by_cases h : Nonempty (i ⟶ j)
      · obtain ⟨g⟩ := h
        obtain ⟨a, ha⟩ := D.mem_eventualRange_iff.mp hx g
        exact ⟨⟨a, fun h => Subsingleton.elim g h ▸ ha⟩⟩
      · exact ⟨⟨(0 : F.obj i), fun g => (h ⟨g⟩).elim⟩⟩
    obtain ⟨b, hb⟩ := nonempty_sections_of_finite_cofiltered_system B
    let z : D.sections := ⟨fun i => (b i).1, fun g => congrArg Subtype.val (hb g)⟩
    let hc' := isLimitOfPreserves U hc
    refine ⟨(Types.isLimitEquivSections hc').symm z, ?_⟩
    change (U.mapCone c).π.app j _ = x
    rw [Types.isLimitEquivSections_symm_apply]
    exact (ConcreteCategory.congr_hom (D.map_id j) (b j).1).symm.trans ((b j).2 (𝟙 j))
  · rintro _ ⟨x, rfl⟩
    apply D.mem_eventualRange_iff.mpr
    intro i g
    exact ⟨c.π.app i x, ConcreteCategory.congr_hom (c.w g) x⟩

/-- A continuous circle-valued character of a profinite additive group is locally
constant. An open subgroup inside the inverse image of a small circle arc is killed
because every positive multiple of each of its elements stays in that subgroup. -/
theorem isLocallyConstant_profinite_character (G : ProfiniteAddGrp.{u}) (χ : G →ₜ+ CircleAdd) :
    IsLocallyConstant χ := by
  let U := (fun a : G => AddCircle.toCircle (χ a)) ⁻¹' Circle.centeredArc (Real.pi / 2)
  have hU : IsOpen U := (Circle.isOpen_centeredArc _).preimage
    (AddCircle.continuous_toCircle.comp χ.continuous)
  have h0 : 0 ∈ U := by
    change AddCircle.toCircle (χ 0) ∈ Circle.centeredArc (Real.pi / 2)
    rw [map_zero, AddCircle.toCircle_zero, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero hU h0
  have hker (a : G) (ha : a ∈ N) : χ a = 0 := by
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro n _
    have := hN (N.nsmul_mem ha n)
    change AddCircle.toCircle (χ (n • a)) ∈ Circle.centeredArc (Real.pi / 2) at this
    rwa [map_nsmul, AddCircle.toCircle_nsmul] at this
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y : G => y - x) ⁻¹' (N : Set G), N.toOpenAddSubgroup.isOpen.preimage
    (continuous_id.sub continuous_const), by simpa using N.zero_mem, ?_⟩
  intro y hy
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hker _ hy

/-- The continuous characters of a profinite limit form the colimit of the finite-level
characters, with structure maps given by pullback along the limit projections. -/
theorem projectiveLimitCharacterIso (c : Cone F) (hc : IsLimit c) :
    Nonempty (IsColimit (projectiveLimitCharacterCocone F c)) := by
  classical
  letI := reflectsColimit_of_reflectsIsomorphisms (finiteDualDiagram F) (forget AddCommGrpCat)
  apply Nonempty.intro
  apply isColimitOfReflects (forget AddCommGrpCat)
  apply Types.FilteredColimit.isColimitOf' (finiteDualDiagram F ⋙ forget AddCommGrpCat)
  · intro χ
    let χ' : c.pt →ₜ+ CircleAdd := χ
    let U := forget₂ ProfiniteAddGrp Profinite
    let lc : LocallyConstant (U.obj c.pt) CircleAdd := ⟨χ', isLocallyConstant_profinite_character _ χ'⟩
    obtain ⟨j, g, hg⟩ := Profinite.exists_locallyConstant (U.mapCone c) (isLimitOfPreserves U hc) lc
    let π : c.pt →+ F.obj j := (c.π.app j).hom.toAddMonoidHom
    let g' : F.obj j → CircleAdd := g
    have agrees (x : c.pt) : χ' x = g' (π x) := congrArg (fun t => t x) hg
    obtain ⟨k, f, hrange⟩ := exists_stage_range_eq_limit_range F c hc j
    let m : F.obj k →+ F.obj j := (F.map f).hom.toAddMonoidHom
    have lift (y : F.obj k) : ∃ z : c.pt, π z = m y := by
      change m y ∈ Set.range (c.π.app j)
      rw [← hrange]
      exact ⟨y, rfl⟩
    let hfun (x : F.obj k) := g' (m x)
    letI : DiscreteTopology (F.obj k) := inferInstance
    let φ : F.obj k →ₜ+ CircleAdd :=
      { toFun := hfun
        map_zero' := by
          change g' (m 0) = 0
          rw [m.map_zero, ← π.map_zero, ← agrees, map_zero]
        map_add' := fun x y => by
          obtain ⟨x', hx⟩ := lift x
          obtain ⟨y', hy⟩ := lift y
          change g' (m (x + y)) = g' (m x) + g' (m y)
          rw [m.map_add, ← hx, ← hy, ← π.map_add, ← agrees, ← agrees, ← agrees, map_add]
        continuous_toFun := continuous_of_discreteTopology }
    refine ⟨k.unop, φ, ?_⟩
    apply ContinuousAddMonoidHom.ext
    intro x
    change χ' x = g (F.map f ((c.π.app k) x))
    exact (agrees x).trans (congrArg g (ConcreteCategory.congr_hom (c.w f) x).symm)
  · intro i x y h
    obtain ⟨k, f, hr⟩ := exists_stage_range_eq_limit_range F c hc (.op i)
    refine ⟨k.unop, f.unop, ?_⟩
    apply ContinuousAddMonoidHom.ext
    intro a
    obtain ⟨z, hz⟩ : ∃ z : c.pt, (c.π.app (.op i)) z = (F.map f) a := by
      change ((F.map f) a) ∈ Set.range (c.π.app (.op i))
      rw [← hr]
      exact ⟨a, rfl⟩
    let xx : F.obj (.op i) →ₜ+ CircleAdd := x
    let yy : F.obj (.op i) →ₜ+ CircleAdd := y
    change xx ((F.map f) a) = yy ((F.map f) a)
    rw [← hz]
    exact congrArg (fun t : c.pt →ₜ+ CircleAdd => t z) h

end NumberField.PontryaginDual
