/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Corollary 1.38 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Module

universe u v w uι uι'

variable {R : Type u} {K : Type v} {L : Type w}
variable [CommRing R] [IsDomain R] [Field K] [Field L]
variable [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
variable [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

namespace NumberField

def IsRelativeIntegralBasis (R : Type u) {K : Type v} {L : Type w} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L] {ι : Type uι}
    (b : Basis ι K L) : Prop :=
  Submodule.span R (Set.range b) = (integralClosure R L).toSubmodule

theorem IsRelativeIntegralBasis.ofBasis {b : Basis ι K L} (bR : Basis ι R (integralClosure R L))
    (h : ∀ i, algebraMap (integralClosure R L) L (bR i) = b i) :
    IsRelativeIntegralBasis R b := by
  let N := (integralClosure R L).toSubmodule
  change Submodule.span R (Set.range b) = N
  have hmap : N.subtype ∘ bR = ⇑b := funext h
  rw [← hmap, Set.range_comp, ← Submodule.map_span, bR.span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem exists_basis_span_eq_integralClosure [IsPrincipalIdealRing R] [IsTorsionFree R L] :
    ∃ (ι : Type uι) (b : Basis ι K L), IsRelativeIntegralBasis R b := by
  classical
  let C := integralClosure R L
  letI : Module.Free R C := IsIntegralClosure.module_free R K L C
  letI : Module.Finite R C := IsIntegralClosure.finite R K L C
  letI : IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R)) L :=
    IsIntegralClosure.isLocalization R K L C
  let e := (Module.finBasis R C).reindex (Equiv.ulift.{uι}).symm
  let b := e.localizationLocalization K (nonZeroDivisors R) L
  exact ⟨_, b, IsRelativeIntegralBasis.ofBasis e
    (fun i ↦ (Basis.localizationLocalization_apply ..).symm)⟩

namespace IsRelativeIntegralBasis

theorem mem_span {b : Basis ι K L} (hb : IsRelativeIntegralBasis R b) {x : L} :
    x ∈ Submodule.span R (Set.range b) ↔ IsIntegral R x := by
  rw [show Submodule.span R (Set.range b) = _ from hb]
  rfl

/-- Apply form of `IsRelativeIntegralBasis`: every element `b i` of a relative integral basis of `L`
over `R` is integral over `R`, i.e. lies in `R′`. -/
theorem isIntegral_apply {b : Basis ι K L} (hb : IsRelativeIntegralBasis R b) (i : ι) :
    IsIntegral R (b i) := by
  exact hb.mem_span.mp (Submodule.subset_span (Set.mem_range_self i))

theorem exists_basis {b : Basis ι K L} (hb : IsRelativeIntegralBasis R b) :
    ∃ bR : Basis ι R (integralClosure R L),
      ∀ i, algebraMap (integralClosure R L) L (bR i) = b i := by
  let e := (b.restrictScalars R).map (LinearEquiv.ofEq _ _ hb)
  exact ⟨e, fun i ↦ by change (((b.restrictScalars R) i : _) : L) = _; simp⟩

theorem reindex (e : ι ≃ ι') {b : Basis ι K L} (hb : IsRelativeIntegralBasis R b) :
    IsRelativeIntegralBasis R (b.reindex e) := by
  change Submodule.span R (Set.range _) = _
  simpa only [Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using
    (show Submodule.span R (Set.range b) = _ from hb)

theorem free {b : Basis ι K L} (hb : IsRelativeIntegralBasis R b) :
    Module.Free R (integralClosure R L) := by
  obtain ⟨e, _⟩ := hb.exists_basis
  exact Module.Free.of_basis e

theorem rank {b : Basis ι K L} (hb : IsRelativeIntegralBasis R b) :
    Module.finrank R (integralClosure R L) = Module.finrank K L := by
  classical
  letI := Module.Finite.finite_basis b
  letI := Fintype.ofFinite ι
  obtain ⟨e, _⟩ := hb.exists_basis
  rw [Module.finrank_eq_card_basis e, Module.finrank_eq_card_basis b]

end IsRelativeIntegralBasis

end NumberField
