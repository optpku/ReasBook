/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Local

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
variable {B H : Type*} [CommRing B] [IsDomain B] [Group H] [Fintype H]

set_option maxHeartbeats 1500000 in
open scoped Classical in
/-- Divisibility by the polynomial of a finite family of distinct roots.
This works over the integer ring itself, so no denominator is introduced. -/
lemma roots_divide {ι : Type*} (s : Finset ι) (y : ι → B) (hy : Function.Injective y)
    (p : B[X]) (hp : ∀ i ∈ s, p.eval (y i) = 0) :
    (∏ i ∈ s, (X - C (y i))) ∣ p := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (hp i (Finset.mem_insert_self i s) :
      p.IsRoot (y i))
    rw [Finset.prod_insert hi,hq]
    apply mul_dvd_mul_left
    apply ih
    intro j hj
    have he := hp j (Finset.mem_insert_of_mem hj)
    rw [hq,eval_mul,eval_sub,eval_X,eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr
      (fun h => hi ((hy h) ▸ hj)))

set_option maxHeartbeats 1500000 in
/-- The difference of a fixed integer and its conjugate is divisible by
the product of the differences of the conjugates of a generator. -/
lemma orbit_dvd {R : Type*} [CommRing R] [Algebra R B]
    (γ : B) (hγ : Algebra.adjoin R {γ} = ⊤) (σ : B ≃+* B)
    (τ : H →* (B ≃+* B)) (hσ : ∀ r : R, σ (algebraMap R B r) = algebraMap R B r)
    (hτ : ∀ h : H, ∀ r : R, τ h (algebraMap R B r) = algebraMap R B r)
    (hi : Function.Injective (fun h : H => τ h γ))
    (d : B) (hd : ∀ h : H, τ h d = d) :
    (∏ h : H, (γ - σ (τ h γ))) ∣ d - σ d := by
  obtain ⟨g,hg⟩ := (AlgHom.range_eq_top _).mp
    ((Algebra.adjoin_singleton_eq_range_aeval R γ).symm.trans hγ) d
  let q := g.map (algebraMap R B)
  have hh (f : B ≃+* B) (hf : ∀ r : R, f (algebraMap R B r) = algebraMap R B r)
      (y : B) : q.eval (f y) = f (q.eval y) := by
    have hm : q.map f.toRingHom = q := by
      unfold q
      rw [Polynomial.map_map,show f.toRingHom.comp (algebraMap R B) = algebraMap R B from
        RingHom.ext hf]
    exact (congrArg (fun p : B[X] => p.eval (f y)) hm.symm).trans (eval_map_apply f.toRingHom y)
  have he : q.eval γ = d := by unfold q; rw [eval_map]; exact hg
  have hr : (∏ h : H, (X-C (σ (τ h γ)))) ∣ q - C (σ d) := by
    refine roots_divide Finset.univ _ (σ.injective.comp hi) _ ?_
    intro h _
    rw [Function.comp_apply,eval_sub,eval_C,hh σ hσ,hh (τ h) (hτ h),he,hd,sub_self]
  have h := map_dvd (evalRingHom γ) hr
  change (∏ h : H, (X-C (σ (τ h γ)))).eval γ ∣ (q - C (σ d)).eval γ at h
  simp only [eval_prod,eval_sub,eval_X,eval_C,he] at h
  exact h

set_option maxHeartbeats 1500000 in
lemma orbit_invariant (γ : B) (τ : H →* (B ≃+* B)) (h : H) (n : ℕ) :
    τ h ((∏ t : H, (X - C (τ t γ))).coeff n) =
      (∏ t : H, (X - C (τ t γ))).coeff n := by
  change (τ h).toRingHom _ = _
  rw [← coeff_map,Polynomial.map_prod]
  congr 1
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulLeft h) (fun t => (X - C (τ t γ))))
  apply Finset.prod_congr rfl
  intro t _
  change (X - C (τ t γ)).map (τ h).toRingHom = X - C (τ (h*t) γ)
  rw [Polynomial.map_sub,map_X,map_C,map_mul]
  rfl

end NumberField.Ramification.Restriction
