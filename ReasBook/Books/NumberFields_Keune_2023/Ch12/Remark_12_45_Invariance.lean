/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Project
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

set_option maxHeartbeats 1200000 in
lemma invariant (hO : ∀ g : G,g • (𝒪[E] : Subring E) = 𝒪[E])
    (v : Valuation E ℤᵐ⁰) [v.Compatible] (g : G) (x : E) : v (g • x) = v x := by
  have h (z : E) : v (g • z) ≤ 1 ↔ v z ≤ 1 := by
    have e (a : E) : v a ≤ 1 ↔ a ∈ (𝒪[E] : Subring E) :=
      (v.vle_one_iff).symm.trans ((valuation E).vle_one_iff)
    rw [e,e z]
    have t := (show g • z ∈ g • (𝒪[E] : Subring E) ↔ z ∈ (𝒪[E] : Subring E) from
      Subring.smul_mem_pointwise_smul_iff)
    rwa [hO] at t
  have hi (a b : E) : v (g • a) ≤ v (g • b) ↔ v a ≤ v b := by
    by_cases hb : b = 0
    · subst b; simp; exact map_eq_zero (MulSemiringAction.toRingEquiv G E g)
    have h0 : 0 < v b := pos_of_ne_zero ((map_ne_zero v).mpr hb)
    have h1 : 0 < v (g • b) := pos_of_ne_zero ((map_ne_zero v).mpr ((map_ne_zero (MulSemiringAction.toRingEquiv G E g)).mpr hb))
    have e := h (a/b)
    rw [show g • (a/b) = (g • a)/(g • b) from map_div₀ (MulSemiringAction.toRingEquiv G E g) a b,map_div₀,map_div₀,div_le_iff₀ h1,div_le_iff₀ h0,one_mul,one_mul] at e
    exact e
  have hi' (a b : E) : v (g • a) < v (g • b) ↔ v a < v b := by
    simp only [lt_iff_not_ge,hi]
  have hx (n : ℕ) (hn : 0 < n) : v (g^n • x) < v x ↔ v (g • x) < v x := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0 : n = 0
      · simp [h0]
      rw [pow_succ',mul_smul]
      specialize ih (by omega)
      by_cases hlt : v (g • x) < v x
      · exact iff_of_true (((hi' _ _).mpr (ih.mpr hlt)).trans hlt) hlt
      · exact iff_of_false (not_lt.mpr ((le_of_not_gt hlt).trans ((hi _ _).mpr
          (le_of_not_gt (mt ih.mp hlt))))) hlt
  have hl : ¬v (g • x) < v x := by
    rw [← hx _ (orderOf_pos g),pow_orderOf_eq_one,one_smul]; exact lt_irrefl _
  obtain he|he := (le_of_not_gt hl).eq_or_lt
  · exact he.symm
  have hgt (n : ℕ) (hn : 0 < n) : v x < v (g^n • x) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0 : n = 0
      · simpa [h0] using he
      rw [pow_succ',mul_smul]
      exact he.trans ((hi' _ _).mpr (ih (by omega)))
  exact False.elim (by simpa using hgt _ (orderOf_pos g))

end NFLocal
