/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_56_Ideal
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberField.Quadratic

open scoped NumberField nonZeroDivisors ComplexConjugate

variable {K : Type*} [Field K] [NumberField K]
  [Algebra.IsQuadraticExtension ℚ K]

set_option maxHeartbeats 1800000 in
lemma nf_emb (s : K) (hs : s ^ 2 = (NumberField.discr K : K))
    (hD : NumberField.discr K < 0) :
    ∃ ι : K →+* ℂ, 0 < (ι s).im := by
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hsq : (σ s) ^ 2 = (NumberField.discr K : ℂ) := by
    rw [← map_pow, hs, map_intCast]
  have hne : (σ s).im ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hsq
    simp [pow_two, Complex.mul_re, hz] at hr
    have hd : (NumberField.discr K : ℝ) < 0 := by
      exact_mod_cast hD
    nlinarith [sq_nonneg (σ s).re]
  rcases lt_or_gt_of_ne hne with hn | hp
  · refine ⟨(starRingEnd ℂ).comp σ.toRingHom, ?_⟩
    change 0 < (conj (σ s)).im
    rw [Complex.conj_im]
    exact neg_pos.mpr hn
  · exact ⟨σ.toRingHom, hp⟩

set_option maxHeartbeats 1800000 in
lemma nf_basis (ι : K →+* ℂ) (s : K) (hs : 0 < (ι s).im)
    (hsInt : IsIntegral ℤ s) (I : (Ideal (𝓞 K))⁰) :
    ∃ u z : K, u ≠ 0 ∧ 0 < (ι z).im ∧ nfRep I u z := by
  have hd : Module.finrank ℚ K = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  let M := I.1.restrictScalars ℤ
  have hdim : Module.finrank ℤ M = 2 :=
    (Ideal.finrank_eq_finrank (NumberField.RingOfIntegers.basis K) I.1
      (mem_nonZeroDivisors_iff_ne_zero.mp I.2)).trans
        ((NumberField.RingOfIntegers.rank K).trans hd)
  let e := Module.finBasisOfFinrankEq ℤ M hdim
  let f : M →ₗ[ℤ] K :=
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap.comp M.subtype
  let u : K := f (e 0)
  let v : K := f (e 1)
  have hu : u ≠ 0 := by
    intro h
    apply e.ne_zero 0
    apply Subtype.ext
    apply IsFractionRing.injective (𝓞 K) K
    change algebraMap (𝓞 K) K (e 0).val = algebraMap (𝓞 K) K 0
    rw [map_zero (algebraMap (𝓞 K) K)]
    exact h
  have hpair : ({u, v} : Set K) = f '' (Set.range e) := by
    rw [← Set.range_comp]
    ext x
    simp [Fin.exists_fin_two, u, v, eq_comm]
  have hspan : Submodule.span ℤ ({u, v} : Set K) = LinearMap.range f := by
    rw [hpair, ← Submodule.map_span, e.span_eq, Submodule.map_top]
  have hmem (y : K) :
      y ∈ ((I.1 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ↔
        y ∈ Submodule.span ℤ ({u, v} : Set K) := by
    rw [hspan, FractionalIdeal.mem_coeIdeal, LinearMap.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, a.property, rfl⟩
  let z : K := v / u
  have huz : u * z = v := by
    dsimp [z]
    field_simp
  have hrep : nfRep I u z := by
    intro y
    unfold nfSpan
    rw [huz]
    exact hmem y
  have hsu : s * u ∈ Submodule.span ℤ ({u, v} : Set K) := by
    apply (hmem (s * u)).mp
    rw [FractionalIdeal.mem_coeIdeal]
    let a : 𝓞 K := ⟨s, hsInt⟩
    refine ⟨a * (e 0).val, I.1.mul_mem_left a (e 0).property, ?_⟩
    rw [map_mul]
    rfl
  have him : (ι z).im ≠ 0 := by
    intro hz
    have hall (y : K) (hy : y ∈ Submodule.span ℤ ({u, v} : Set K)) :
        (ι (y / u)).im = 0 := by
      refine Submodule.span_induction
        (p := fun x _ => (ι (x / u)).im = 0) ?_ ?_ ?_ ?_ hy
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with hx | hx
        · subst x
          rw [div_self hu, map_one, Complex.one_im]
        · have hx' : x = v := Set.mem_singleton_iff.mp hx
          subst x
          exact hz
      · simp
      · intro x y _ _ hx hy
        rw [add_div, map_add, Complex.add_im, hx, hy, add_zero]
      · intro n x _ hx
        rw [zsmul_eq_mul, mul_div_assoc, map_mul, map_intCast]
        simp only [Complex.mul_im, Complex.intCast_im, hx, mul_zero, zero_mul, add_zero]
    have hc := hall (s * u) hsu
    rw [mul_div_cancel_right₀ _ hu] at hc
    exact (ne_of_gt hs) hc
  have hflip (t : K) : nfSpan u (-t) ≤ nfSpan u t := by
    unfold nfSpan
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · subst x
      exact Submodule.subset_span (by simp)
    · have hx' : x = u * (-t) := Set.mem_singleton_iff.mp hx
      rw [hx', mul_neg]
      exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
  rcases lt_or_gt_of_ne him with hn | hp
  · refine ⟨u, -z, hu, ?_, ?_⟩
    · rw [map_neg, Complex.neg_im]
      exact neg_pos.mpr hn
    · have heq : nfSpan u (-z) = nfSpan u z := by
        apply le_antisymm (hflip z)
        simpa only [neg_neg] using hflip (-z)
      intro y
      rw [heq]
      exact hrep y
  · exact ⟨u, z, hu, hp, hrep⟩

end NumberField.Quadratic
