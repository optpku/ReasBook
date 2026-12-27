/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Expansion
public import NumberFields_Keune_2023.Ch13.Definition_13_74_RayClassCoeff

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma group_norm (C : M.RayClassGroup) {s : ℂ} (hs : 1 < s.re) :
    partialZeta M C s = LSeries (fun n => (rayClassCoeff M C n : ℂ)) s := by
  let S : Set (Ideal (𝓞 K))⁰ := {a | ∃ h, idealClass M a h = C}
  let N : S → ℕ := fun a => Ideal.absNorm a.val.val
  let f : S → ℂ := fun a => 1 / (N a : ℂ) ^ s
  have he : partialZeta M C s = ∑' a, f a := by
    let g : (Ideal (𝓞 K))⁰ → ℂ := fun b => 1 / (Ideal.absNorm b.val : ℂ) ^ s
    unfold partialZeta
    change _ = ∑' a : S, g a.val
    rw [tsum_subtype]
    unfold g
    apply tsum_congr
    intro a
    by_cases h : FractionalIdeal.mk0 K a ∈ M.coprimeSubgroup
    · by_cases h' : idealClass M a h = C <;> simp [S,h,h']
    · simp [S,h]
  have hf : Summable f := (weighted (K := K) (fun _ => 1) (fun _ => by simp) hs).subtype S
  let e := Equiv.sigmaFiberEquiv N
  let F := fun z => f (e z)
  have hF : Summable F := e.summable_iff.mpr hf
  have fin (n : ℕ) : Finite {a : S // N a = n} := by
    letI : Finite {a : Ideal (𝓞 K) // Ideal.absNorm a = n} := Ideal.finite_setOf_absNorm_eq n
    exact Finite.of_injective (fun a => (⟨a.val.val.val,a.property⟩ :
      {a : Ideal (𝓞 K) // Ideal.absNorm a = n})) (fun _ _ h =>
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun b : {a : Ideal (𝓞 K) // Ideal.absNorm a = n} => b.val) h))))
  rw [he,← e.tsum_eq f,hF.tsum_sigma' (fun n => by letI := fin n;exact Summable.of_finite)]
  unfold LSeries
  apply tsum_congr
  intro n
  letI := fin n
  letI := Fintype.ofFinite {a : S // N a = n}
  have hc : Nat.card {a : S // N a = n} = rayClassCoeff M C n := by
    apply Nat.card_congr
    exact { toFun := fun a => ⟨a.val.val,a.property,a.val.property⟩
            invFun := fun a => ⟨⟨a.val,a.property.2⟩,a.property.1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  have ht (a : {a : S // N a = n}) : F ⟨n,a⟩ = 1 / (n : ℂ) ^ s := by
    change 1 / (N a.val : ℂ) ^ s = _
    rw [a.property]
  change (∑' a : {a : S // N a = n}, F ⟨n,a⟩) = _
  rw [tsum_fintype]
  simp_rw [ht]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,hc]
  by_cases hn : n = 0
  · have hs0 : s ≠ 0 := by intro h; simp [h] at hs;exact (not_lt_of_ge zero_le_one) hs
    subst n
    simp [_root_.LSeries.term_zero,hs0]
  · rw [_root_.LSeries.term_of_ne_zero hn]
    ring

end NumberField.Modulus.NFRay
