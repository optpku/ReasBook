/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Orbit

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open Polynomial
variable {R A B H : Type*} [CommRing R] [CommRing A] [CommRing B] [IsDomain B]
    [Group H] [Fintype H] [Algebra R B] [Algebra R A]

set_option maxHeartbeats 1500000 in
/-- If the generator is fixed modulo an ideal, the whole integer ring is. -/
lemma fixed_mod (d : A) (hd : Algebra.adjoin R {d} = ⊤)
    (σ : A ≃+* A) (hσ : ∀ r : R, σ (algebraMap R A r) = algebraMap R A r)
    (a : A) : a - σ a ∈ Ideal.span {d - σ d} := by
  let I : Ideal A := Ideal.span {d-σ d}
  have ha : a ∈ Algebra.adjoin R {d} := by rw [hd]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact Ideal.subset_span (Set.mem_singleton _)
  | algebraMap r => rw [hσ,sub_self]; exact I.zero_mem
  | add x y _ _ hx hy =>
      rw [map_add,add_sub_add_comm]
      exact I.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact I.mul_sub_mul_mem hx hy

set_option maxHeartbeats 1500000 in
lemma orbit_span (f : A →+* B) (γ : B) (d : A)
    (hγ : Algebra.adjoin R {γ} = ⊤) (hd : Algebra.adjoin R {d} = ⊤)
    (σ : B ≃+* B) (ρ : A ≃+* A) (τ : H →* (B ≃+* B))
    (hσ : ∀ r : R, σ (algebraMap R B r) = algebraMap R B r)
    (hρ : ∀ r : R, ρ (algebraMap R A r) = algebraMap R A r)
    (hτ : ∀ h : H, ∀ r : R, τ h (algebraMap R B r) = algebraMap R B r)
    (hi : Function.Injective (fun h : H => τ h γ))
    (hf : ∀ a, σ (f a) = f (ρ a))
    (hfixed : ∀ b, (∀ h, τ h b = b) ↔ ∃ a, f a = b) :
    Ideal.span {∏ h : H, (γ - σ (τ h γ))} = Ideal.span {f (d - ρ d)} := by
  let I := Ideal.span {f (d - ρ d)}
  let π := Ideal.Quotient.mk I
  let p : B[X] := ∏ h : H, (X - C (τ h γ))
  have he : p.map π = (p.map σ.toRingHom).map π := by
    ext n
    rw [coeff_map,coeff_map,coeff_map]
    obtain ⟨a,ha⟩ := (hfixed (p.coeff n)).mp (fun h => orbit_invariant γ τ h n)
    rw [← ha]
    change π (f a) = π (σ (f a))
    rw [hf,← sub_eq_zero,← map_sub,← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr
      (map_dvd f (Ideal.mem_span_singleton.mp (fixed_mod d hd ρ hρ a)))
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h0 : p.eval γ = 0 := by
      unfold p
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (1:H)) (by rw [eval_sub,eval_X,eval_C,map_one]; exact sub_self _)
    have hp : (p.map σ.toRingHom).eval γ = ∏ h : H, (γ - σ (τ h γ)) := by
      unfold p
      rw [Polynomial.map_prod,eval_prod]
      simp only [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
      rfl
    change π _ = 0
    rw [← hp,← eval_map_apply,← he,eval_map_apply,h0,map_zero]
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton,map_sub,← hf]
    exact orbit_dvd γ hγ σ τ hσ hτ hi _ ((hfixed _).mpr ⟨d,rfl⟩)

end NumberField.Ramification.Restriction
