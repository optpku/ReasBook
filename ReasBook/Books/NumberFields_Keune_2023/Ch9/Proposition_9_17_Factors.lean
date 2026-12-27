/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Gauss
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant

@[expose] public noncomputable section
namespace NFQuad
set_option maxHeartbeats 1000000 in
lemma star_fact (m : ℤ) (hm : Squarefree m) (h : 2 < m.natAbs) :
    ∃ (p : ℕ) (b : ℤ), p.Prime ∧ Odd p ∧ m = starP p * b ∧
      Squarefree b ∧ b.natAbs < m.natAbs ∧
      (quadraticDiscriminant m).natAbs = p*(quadraticDiscriminant b).natAbs ∧
      p.Coprime (quadraticDiscriminant b).natAbs := by
  have h0 := Int.squarefree_natAbs.mpr hm
  have he : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m.natAbs := by
    by_cases h2 : 2 ∣ m.natAbs
    · obtain ⟨c,hc⟩ := h2
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
      have hn : p ≠ 2 := by
        rintro rfl
        exact (show ¬ IsUnit (2:ℕ) by simp) (h0 2 (by rw [hc]; exact mul_dvd_mul_left _ hd))
      exact ⟨p,hp,hp.eq_two_or_odd'.resolve_left hn,by rw [hc]; exact dvd_mul_of_dvd_right hd _⟩
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m.natAbs ≠ 1)
      exact ⟨p,hp,hp.eq_two_or_odd'.resolve_left (by rintro rfl;contradiction),hd⟩
  obtain ⟨p,hp,ho,hd⟩ := he
  have ha : (starP p).natAbs = p := by unfold starP;split <;> simp
  have hs : starP p % 4 = 1 := by
    obtain ⟨k,hk⟩ := ho
    unfold starP;split <;> omega
  have hd' : starP p ∣ m := Int.natAbs_dvd_natAbs.mp (by rwa [ha])
  obtain ⟨b,hb⟩ := hd'
  have hm' : m.natAbs = p*b.natAbs := by rw [hb,Int.natAbs_mul,ha]
  have hn : ¬p ∣ b.natAbs := fun ht => (Nat.prime_iff.mp hp).not_unit
    (h0 p (by rw [hm'];exact mul_dvd_mul_left _ ht))
  have hlt : b.natAbs < m.natAbs := by
    have hp' := hp.one_lt
    have hb' : 0 < b.natAbs := Nat.pos_of_mul_pos_left (hm' ▸ (by omega : 0 < m.natAbs) : 0 < p*b.natAbs)
    nlinarith
  have hmod : m%4 = b%4 := by
    rw [hb,Int.mul_emod,hs,one_mul,Int.emod_emod]
  have hc := hp.coprime_iff_not_dvd.mpr hn
  refine ⟨p,b,hp,ho,hb,hm.squarefree_of_dvd ⟨starP p,by rw [hb,mul_comm]⟩,hlt,?_,?_⟩
  · unfold quadraticDiscriminant
    rw [hmod]; split
    · exact hm'
    · rw [Int.natAbs_mul,Int.natAbs_mul,hm']; ring
  · unfold quadraticDiscriminant;split
    · exact hc
    · rw [Int.natAbs_mul]
      exact (ho.coprime_two_right.pow_right 2).mul_right hc
end NFQuad
