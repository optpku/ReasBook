/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Moment
public import Mathlib.NumberTheory.Wilson

@[expose] public noncomputable section
namespace NFSign
open Polynomial Finset
variable (p : ℕ) [hp : Fact p.Prime]

def G : ℤ[X] := ∑ x : ZMod p, C (quadraticChar (ZMod p) x) * X^x.val
def R (m : ℕ) : ℤ[X] := ∏ i ∈ range m, (X^(2*i+1)-X^(p-(2*i+1)))

set_option maxHeartbeats 1400000 in
lemma G_moment (m : ℕ) (h : p = 2 * m + 1) :
    mom p m ((G p).map (Int.castRingHom (ZMod p))) = -1 := by
  have he : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hm : 0 < m := by have := hp.out.two_le; omega
  unfold G
  rw [Polynomial.map_sum,map_sum]
  have term (x : ZMod p) :
      mom p m ((C (quadraticChar (ZMod p) x) * X^x.val).map
        (Int.castRingHom (ZMod p))) = (1 : ZMod p) - if x = 0 then 1 else 0 := by
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,mom_term,
      ZMod.natCast_zmod_val, Int.coe_castRingHom]
    change (quadraticChar (ZMod p) x : ZMod p) * x^m = _
    rw [quadraticChar_eq_pow_of_char_ne_two' he,
      ZMod.card,show p / 2 = m by omega,← pow_add,show m+m = p-1 by omega]
    by_cases hx : x = 0
    · simp [hx,zero_pow (show p-1 ≠ 0 by omega)]
    · simp [hx,ZMod.pow_card_sub_one_eq_one hx]
  simp_rw [term]
  simp [sum_sub_distrib,ZMod.card]

lemma linear_factor (j : ℕ) (h : j < p) :
    ∃ f : (ZMod p)[X], X^j-X^(p-j) = (X-1)*f ∧ f.eval 1 = 2 * (j : ZMod p) := by
  have hd : (X-C 1 : (ZMod p)[X]) ∣ X^j-X^(p-j) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot.def])
  rw [map_one] at hd
  obtain ⟨f,hf⟩ := hd
  refine ⟨f,hf,?_⟩
  have he := congrArg (fun g : (ZMod p)[X] => (derivative g).eval 1) hf
  simp [derivative_sub,derivative_X_pow,derivative_mul,Nat.cast_sub h.le] at he
  rw [← he]
  ring

set_option maxHeartbeats 1400000 in
lemma R_moment_aux (m : ℕ) (h : 2 * m < p) :
    ∃ f : (ZMod p)[X], (R p m).map (Int.castRingHom (ZMod p)) = (X-1)^m*f ∧
      (m.factorial : ZMod p)* f.eval 1 = ((2*m).factorial : ZMod p) := by
  induction m with
  | zero => exact ⟨1,by simp [R],by simp⟩
  | succ m ih =>
    obtain ⟨f,hf,he⟩ := ih (by omega)
    obtain ⟨g,hg,hg1⟩ := linear_factor p (2*m+1) (by omega)
    refine ⟨f*g,?_,?_⟩
    · unfold R at *
      rw [prod_range_succ,Polynomial.map_mul,hf,Polynomial.map_sub,Polynomial.map_pow,
        Polynomial.map_pow,map_X,hg,pow_succ]; ring
    · rw [eval_mul,hg1,show 2*(m+1)=2*m+1+1 by omega,Nat.factorial_succ (2*m+1),
        Nat.factorial_succ (2*m),Nat.factorial_succ m]
      push_cast
      rw [← he]
      ring

lemma R_moment (m : ℕ) (h : p = 2 * m + 1) :
    mom p m ((R p m).map (Int.castRingHom (ZMod p))) = -1 := by
  obtain ⟨f,hf,he⟩ := R_moment_aux p m (by omega)
  rw [hf,mom_shift,he,show 2*m = p-1 by omega,ZMod.wilsons_lemma]
end NFSign
