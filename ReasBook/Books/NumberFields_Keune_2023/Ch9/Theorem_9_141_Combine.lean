/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Base

@[expose] public noncomputable section
namespace NFSign
open DirichletCharacter Complex

lemma mul_neg_one {a b : ℕ} (u : DirichletCharacter ℂ a) (v : DirichletCharacter ℂ b) :
    u.mul v (-1) = u (-1) * v (-1) := by
  have e {n m : ℕ} (w : DirichletCharacter ℂ n) (h : n ∣ m) :
      w.changeLevel h (-1) = w (-1) := by
    simpa using w.changeLevel_eq_cast_of_dvd' h (a := (-1:ℤ)) ⟨-1,0,by simp⟩
  rw [DirichletCharacter.mul,MulChar.mul_apply,e,e]

set_option maxHeartbeats 1500000 in
lemma good_mul {p b : ℕ} [Fact p.Prime] [NeZero b] [NeZero (Nat.lcm p b)]
    (ho : Odd p) (hc : p.Coprime b) (v : DirichletCharacter ℂ b) (hv : Good v) :
    Good (DirichletCharacter.mul (leg p) v) := by
  obtain ⟨⟨r,hr,er⟩,hu⟩ := leg_good p ho
  obtain ⟨⟨s,hs,es⟩,hw⟩ := hv
  constructor
  · refine ⟨r*s,mul_pos hr hs,?_⟩
    have hj : ((jacobiSym (b:ℤ) p : ℤ) : ℂ)^2 = 1 := by
      rw [← Int.cast_pow,jacobiSym.sq_one,Int.cast_one]
      simpa [Int.gcd_eq_natAbs] using hc.symm.gcd_eq_one
    rw [NFCRT.gaussian _ _ hc,er,es,leg_nat,hw p ho, mul_neg_one,leg_neg p ho,
      ← mul_assoc (jacobiSym b p : ℂ) (jacobiSym b p : ℂ),← sq,hj,one_mul,ofReal_mul]
    have hh : v (-1) = 1 ∨ v (-1) = -1 := v.even_or_odd
    rcases hh with h|h <;> rw [h] <;> by_cases hp : p % 4 = 1 <;>
      norm_num [hp] <;> ring_nf
    norm_num [Complex.I_sq]
  · intro n hn
    rw [NFCRT.prod_eval _ _ hc,hu n hn,hw n hn,mul_neg_one,show ((Nat.lcm p b):ℤ)=(p:ℤ)*b by rw [hc.lcm_eq_mul,Nat.cast_mul],
      jacobiSym.mul_left,Int.cast_mul]
    split <;> ring

set_option maxHeartbeats 1500000 in
lemma good_lcm {p b : ℕ} [Fact p.Prime] [NeZero b] [NeZero (Nat.lcm p b)]
    (ho : Odd p) (hc : p.Coprime b)
    (ih : ∀ v : DirichletCharacter ℂ b, v.IsQuadratic → v.IsPrimitive → Good v)
    (w : DirichletCharacter ℂ (Nat.lcm p b)) (hq : w.IsQuadratic) (hp : w.IsPrimitive) :
    Good w := by
  obtain ⟨⟨u,v⟩,e⟩ := split_surj hc w
  change u.mul v = w at e
  subst w
  obtain ⟨h1,h2,h3,h4⟩ := split_props hc u v hq hp
  rw [prime_unique p ho u h1 h3]
  exact good_mul ho hc v (ih v h2 h4)
end NFSign
