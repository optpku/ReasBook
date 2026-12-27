/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! # Proposition 11.4 · Keune, *Number Fields* -/

@[expose] public section

universe u

open IntermediateField Polynomial

namespace Padic

theorem exists_isAlgebraic_adjoin_eq (p : ℕ) [Fact p.Prime] {F : Type u} [Field F]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [Algebra ℚ F] (α : F) :
    ∃ β : F, IsAlgebraic ℚ β ∧ ℚ_[p]⟮α⟯ = ℚ_[p]⟮β⟯ := by
  classical
  let K := ℚ_[p]
  let E := AlgebraicClosure K
  letI : NormedField E := spectralNorm.normedField K E
  letI : NormedAlgebra K E := spectralNorm.normedAlgebra K E
  let i : F →ₐ[K] E := IsAlgClosed.lift
  let a : E := i α
  let f := minpoly K a
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hfmon : f.Monic := minpoly.monic ha
  have hdeg : f.natDegree ≠ 0 := (minpoly.irreducible ha).natDegree_pos.ne'
  let conjugates : Finset E := {x ∈ (f.rootSet E).toFinset | x ≠ a}
  let δ : ℝ := if h : conjugates.Nonempty then
      (conjugates.image fun x => ‖a - x‖).min' (Finset.image_nonempty.mpr h) else 1
  have hδ : 0 < δ := by
    by_cases h : conjugates.Nonempty <;> simp only [h, ↓reduceDIte, δ]
    · rw [Finset.lt_min'_iff]
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      have hxa : x ≠ a := (Finset.mem_filter.mp hx).2
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hxa.symm)
    · exact zero_lt_one
  have hdist (x : E) (hx : IsConjRoot K a x) (hne : a ≠ x) : δ ≤ ‖a - x‖ := by
    have hmem : x ∈ conjugates := Finset.mem_filter.mpr
      ⟨Set.mem_toFinset.mpr ((isConjRoot_iff_mem_minpoly_rootSet ha).mp hx), hne.symm⟩
    simp only [δ, show conjugates.Nonempty from ⟨x, hmem⟩, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  have heps : 0 < (δ / max ‖a‖ 1) ^ f.natDegree / (f.natDegree + 1) := by positivity
  have hdense : DenseRange (algebraMap ℚ K) := Padic.denseRange_ratCast p
  obtain ⟨g, hgmon, hgdeg, hgcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hdense hfmon heps
  let gK := g.map (algebraMap ℚ K)
  have hgKmon : gK.Monic := hgmon.map _
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    heps (minpoly.aeval K a) hfmon hgKmon (by simpa [gK] using hgdeg.symm) hgcoeff
    (IsAlgClosed.splits _)
  have hab' : ‖a - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
      ← Real.rpow_mul (div_pos hδ (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : 0 < max ‖a‖ 1).ne'] using hab
    · simp [hdeg]
    · positivity
  have hbint : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have habmem : a ∈ K⟮b⟯ := IsKrasner.krasner
    (minpoly.irreducible ha).separable (IsAlgClosed.splits _) hbint
    (fun x hx hne => hab'.trans_le (hdist x hx hne))
  have hbeval : aeval b gK = 0 := by
    have hbroot := (Polynomial.mem_roots' (p := gK.map (algebraMap K E))).mp hb
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hbroot.2
  have hEq : K⟮a⟯ = K⟮b⟯ := by
    letI : FiniteDimensional K K⟮b⟯ := adjoin.finiteDimensional hbint
    apply eq_of_le_of_finrank_le (adjoin_simple_le_iff.mpr habmem)
    rw [adjoin.finrank ha, adjoin.finrank hbint]
    calc
      (minpoly K b).natDegree ≤ gK.natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd K b hbeval) hgKmon.ne_zero
      _ = (minpoly K a).natDegree := by simpa [gK] using hgdeg.symm
  have hbmem : b ∈ i.fieldRange := by
    have h : K⟮a⟯ ≤ i.fieldRange := adjoin_simple_le_iff.mpr ⟨α, rfl⟩
    rw [hEq] at h
    exact h (mem_adjoin_simple_self K b)
  obtain ⟨β, hiβ⟩ := AlgHom.mem_fieldRange.mp hbmem
  refine ⟨β, ?_, ?_⟩
  · refine ⟨g, hgmon.ne_zero, ?_⟩
    let iQ : F →ₐ[ℚ] E :=
      { i.toRingHom with commutes' := i.toRingHom.map_rat_algebraMap }
    apply iQ.injective
    change iQ (aeval β g) = iQ 0
    rw [← aeval_algHom_apply iQ β g, show iQ (0 : F) = 0 from map_zero iQ]
    change aeval (i β) g = 0
    rw [hiβ]
    letI : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq
      (fun q => ((algebraMap K E).map_rat_algebraMap q).symm)
    rw [← Polynomial.aeval_map_algebraMap K]
    exact hbeval
  · apply map_injective i
    change (K⟮α⟯).map i = (K⟮β⟯).map i
    rw [adjoin_map, adjoin_map, Set.image_singleton, Set.image_singleton, hiβ]
    exact hEq

end Padic
