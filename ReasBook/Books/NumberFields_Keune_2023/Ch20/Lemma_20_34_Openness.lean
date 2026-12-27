/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Idele
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

open scoped NumberField WithZero
open NumberField.InfinitePlace IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

theorem rayIdeleOpenSubgroup_isOpen (𝔪 : Modulus K) :
    IsOpen (𝔪.rayIdeleSubgroup : Set (IdeleGroup K)) := by
  let P := HeightOneSpectrum (𝓞 K)
  let A := FiniteAdeleRing (𝓞 K) K
  let f : IdeleGroup K → A := fun x => (x : AdeleRing (𝓞 K) K).2
  let g : IdeleGroup K → A := fun x => (↑(x⁻¹) : AdeleRing (𝓞 K) K).2
  have hf : Continuous f := continuous_snd.comp Units.continuous_val
  have hg : Continuous g := continuous_snd.comp Units.continuous_coe_inv
  have hdiv : ∀ p : P, 0 < 𝔪.finiteExponent p → p.asIdeal ∣ 𝔪.finitePart := by
    intro p hp
    apply (Associates.count_ne_zero_iff_dvd 𝔪.finitePart_ne_bot p.irreducible).mp
    exact Nat.ne_of_gt hp
  have hfin : {p : P | 0 < 𝔪.finiteExponent p}.Finite := by
    exact (Ideal.finite_factors 𝔪.finitePart_ne_bot).subset (fun p hp => hdiv p hp)
  have hpos : IsOpen {x : IdeleGroup K | ∀ p : P, 0 < 𝔪.finiteExponent p →
      Valued.v (f x p - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))} := by
    simp only [Set.setOf_forall]
    apply hfin.isOpen_biInter
    intro p hp
    obtain ⟨y, hy⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K p
      (WithZero.exp (-(𝔪.finiteExponent p : ℤ)))
    let w := Valued.v (R := p.adicCompletion K)
    have hc (a b : p.adicCompletion K) : w.restrict a ≤ w.restrict b ↔ w a ≤ w b := by
      exact Valuation.restrict_le_iff w
    have hr : w.restrict y ≠ 0 := by
      intro he
      have hle : w.restrict y ≤ w.restrict 0 := by rw [he, map_zero]
      have hz := (hc y 0).mp hle
      rw [map_zero] at hz
      have hz' : w y = 0 := le_antisymm hz bot_le
      change Valued.v y = 0 at hz'
      rw [hy] at hz'
      simpa using hz'
    have hb : IsOpen {z : p.adicCompletion K | w.restrict z ≤ w.restrict y} := by
      exact Valued.isOpen_closedBall (R := p.adicCompletion K) hr
    have hb' : IsOpen {z : p.adicCompletion K |
        Valued.v z ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))} := by
      rw [← hy]
      simp only [hc] at hb
      exact hb
    have hev : Continuous (fun a : A => a p) := by
      apply RestrictedProduct.continuous_eval
    exact hb'.preimage ((hev.comp hf).sub continuous_const)
  let U : Set A := {a | ∀ p : P, 𝔪.finiteExponent p = 0 →
    a p ∈ p.adicCompletionIntegers K}
  have hU : IsOpen U := by
    unfold U
    apply RestrictedProduct.isOpen_forall_imp_mem (p := fun p : P => 𝔪.finiteExponent p = 0)
    all_goals
      intro p
      apply Valued.isOpen_valuationSubring
  have hzero : IsOpen {x : IdeleGroup K | ∀ p : P, 𝔪.finiteExponent p = 0 →
      Valued.v (f x p) = 1} := by
    have heq : {x : IdeleGroup K | ∀ p : P, 𝔪.finiteExponent p = 0 →
        Valued.v (f x p) = 1} = f ⁻¹' U ∩ g ⁻¹' U := by
      ext x
      change (∀ p : P, 𝔪.finiteExponent p = 0 → Valued.v (f x p) = 1) ↔
        (∀ p : P, 𝔪.finiteExponent p = 0 → Valued.v (f x p) ≤ 1) ∧
        (∀ p : P, 𝔪.finiteExponent p = 0 → Valued.v (g x p) ≤ 1)
      have hmul (p : P) : Valued.v (f x p) * Valued.v (g x p) = 1 := by
        have hcoord : f x p * g x p = 1 :=
          congrArg (fun a : AdeleRing (𝓞 K) K => a.2 p) x.val_inv
        rw [← map_mul, hcoord, map_one]
      constructor
      · intro h
        refine ⟨fun p hp => (h p hp).le, fun p hp => ?_⟩
        have h' := hmul p
        rw [h p hp, one_mul] at h'
        exact h'.le
      · rintro ⟨ha, hb⟩ p hp
        apply le_antisymm (ha p hp)
        calc
          1 = Valued.v (f x p) * Valued.v (g x p) := (hmul p).symm
          _ ≤ Valued.v (f x p) * 1 := mul_le_mul_of_nonneg_left (hb p hp) bot_le
          _ = Valued.v (f x p) := mul_one _
    rw [heq]
    exact (hU.preimage hf).inter (hU.preimage hg)
  have hinf : IsOpen {x : IdeleGroup K | ∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal,
      0 < Completion.extensionEmbeddingOfIsReal hv ((x : AdeleRing (𝓞 K) K).1 v)} := by
    simp only [Set.setOf_forall]
    apply (Set.toFinite _).isOpen_biInter
    intro v _
    apply isOpen_iInter_of_finite
    intro hv
    have hev : Continuous (fun x : IdeleGroup K => (x : AdeleRing (𝓞 K) K).1 v) :=
      (continuous_apply v).comp (continuous_fst.comp Units.continuous_val)
    exact isOpen_lt continuous_const
      ((Completion.isometry_extensionEmbeddingOfIsReal hv).continuous.comp hev)
  have heq : (𝔪.rayIdeleSubgroup : Set (IdeleGroup K)) =
      {x : IdeleGroup K | ∀ p : P, 0 < 𝔪.finiteExponent p →
        Valued.v (f x p - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))} ∩
      ({x : IdeleGroup K | ∀ p : P, 𝔪.finiteExponent p = 0 → Valued.v (f x p) = 1} ∩
       {x : IdeleGroup K | ∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal,
         0 < Completion.extensionEmbeddingOfIsReal hv ((x : AdeleRing (𝓞 K) K).1 v)}) := by
    ext x
    rfl
  rw [heq]
  exact hpos.inter (hzero.inter hinf)

def rayIdeleOpenSubgroup (𝔪 : Modulus K) : OpenSubgroup (IdeleGroup K) :=
  ⟨𝔪.rayIdeleSubgroup, 𝔪.rayIdeleOpenSubgroup_isOpen⟩

/-- The subgroup underlying the bundled open subgroup `rayIdeleOpenSubgroup 𝔪` is the ray idèle
subgroup `𝔪.rayIdeleSubgroup`. -/
@[simp]
theorem rayIdeleOpenSubgroup_toSubgroup (𝔪 : Modulus K) :
    (𝔪.rayIdeleOpenSubgroup : Subgroup (IdeleGroup K)) = 𝔪.rayIdeleSubgroup :=
  rfl

/-- Membership in the bundled open subgroup `rayIdeleOpenSubgroup 𝔪` agrees with membership in
the ray idèle subgroup `𝔪.rayIdeleSubgroup`, hence with the congruence, unit, and positivity
conditions of `mem_rayIdeleSubgroup_iff`. -/
@[simp]
theorem mem_rayIdeleOpenSubgroup (𝔪 : Modulus K) {x : IdeleGroup K} :
    x ∈ 𝔪.rayIdeleOpenSubgroup ↔ x ∈ 𝔪.rayIdeleSubgroup :=
  Iff.rfl

/-- The carrier of the bundled open subgroup `rayIdeleOpenSubgroup 𝔪` is the ray idèle subgroup
`𝔪.rayIdeleSubgroup`, so the bundled and unbundled presentations agree on the underlying set. -/
theorem isOpen_rayIdeleSubgroup_iff (𝔪 : Modulus K) :
    (𝔪.rayIdeleOpenSubgroup : Set (IdeleGroup K)) =
      (𝔪.rayIdeleSubgroup : Set (IdeleGroup K)) :=
  rfl

end Modulus

end NumberField
