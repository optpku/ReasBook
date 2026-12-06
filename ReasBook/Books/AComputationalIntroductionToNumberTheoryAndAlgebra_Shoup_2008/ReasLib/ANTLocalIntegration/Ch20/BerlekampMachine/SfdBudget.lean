/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagComplete
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
def sfdEnvelope (C : ℕ) := 16*C+1000000
def factorWork (D q : ℕ) := D^3+D^2*Nat.size D*Nat.size q

theorem preprocessing_budget (C D d q prior : ℕ) (pos : 0 < D) (le : d ≤ D)
    (paid : prior ≤ C*(D^2+D*Nat.size q)+4*(D+1)^2) :
    prior+8192*factorWork d q+Tag.postCharge D ≤ sfdEnvelope C*factorWork D q := by
  have pp : 1 ≤ Nat.size D := Nat.size_pos.mpr pos
  have p1 : D ≤ D^2 := by nlinarith only [Nat.mul_le_mul_left D pos]
  have p2 : D^2 ≤ D^3 := by nlinarith only [Nat.mul_le_mul_left (D^2) pos]
  have p3 := Nat.mul_le_mul_right (Nat.size q) (p1.trans (show D^2 ≤ D^2*Nat.size D by nlinarith only [Nat.mul_le_mul_left (D^2) pp]))
  have prep : D^2+D*Nat.size q ≤ factorWork D q := add_le_add p2 p3
  have scale : factorWork d q ≤ factorWork D q := by
    exact add_le_add (Nat.pow_le_pow_left le 3)
      (Nat.mul_le_mul_right (Nat.size q) (Nat.mul_le_mul (Nat.pow_le_pow_left le 2) (Nat.size_le_size le)))
  have overhead : 4*(D+1)^2+Tag.postCharge D ≤ 21*D^3 := by
    unfold Tag.postCharge;nlinarith only [p1,p2,pos]
  have cheap : D^3 ≤ factorWork D q := Nat.le_add_right _ _
  unfold sfdEnvelope
  nlinarith only [paid,Nat.mul_le_mul_left C prep,Nat.mul_le_mul_left 8192 scale,overhead,
    Nat.mul_le_mul_left 21 cheap,Nat.zero_le (C*factorWork D q),Nat.zero_le (factorWork D q)]

theorem preprocessing_room (C D d pre : ℕ) (le : d ≤ D) (budget : pre ≤ (8*C+262200)*(D+1)^2) :
    max (max pre (4*(D+1))) (2*((d+1)+8192*(d+1)^2)) ≤ 2*Tag.postCap C D ∧
      2*Tag.postCap C D ≤ (D+1)+sfdEnvelope C*(D+1)^2 := by
  have w := D+1
  have wp : 1 ≤ D+1 := Nat.le_add_left 1 _
  have wq : D+1 ≤ (D+1)^2 := by nlinarith only [Nat.mul_le_mul_left (D+1) wp]
  have pq := Nat.pow_le_pow_left (Nat.add_le_add_right le 1) 2
  have non : 0 ≤ C*(D+1)^2 := Nat.zero_le _
  have m : pre ≤ 2*Tag.postCap C D := by unfold Tag.postCap;nlinarith only [budget,non,Nat.zero_le ((D+1)^2)]
  constructor
  · apply max_le
    · apply max_le m
      unfold Tag.postCap;nlinarith only [wp,wq,non]
    · unfold Tag.postCap;nlinarith only [Nat.add_le_add_right le 1,wq,pq,non]
  · unfold Tag.postCap sfdEnvelope;nlinarith only [Nat.zero_le ((D+1)^2),Nat.zero_le (D+1)]
end ANTLocal.Ch20.Berlekamp.Handoff
end
