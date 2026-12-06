/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ComposeBounds
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

/-- Bound the exact charges of precomputation, all two-table iterations and degree scanning.
The on-tape scalar temporary sits immediately beyond the final padded row. -/
theorem frobenius_batch_budget (A d k : ℕ) (hd : 0 < d) (hm : k+2 ≤ A*(d.sqrt+1)) :
    let h := d.sqrt+1
    let n := 2*(k+1)
    let p := 9*d+3 + h*d
    2*(4*d*d*h)+(2*k+2)*(h*(4*d*d+2*d*h))+n*d ≤ (100*A)*d^3 ∧
    p+(n+1)*(h*h)+1 ≤ (18+8*A)*d*h := by
  let h := d.sqrt+1
  let N := 2*(k+1)
  let prep := 4*d*d*h
  let step := h*(4*d*d+2*d*h)
  have bound := (table_composition_budget A d (k+2) hd hm).1
  change 2*(k+2)*(prep+step) ≤ (96*A)*d^3 at bound
  change k+2 ≤ A*h at hm
  have nh : N ≤ 2*A*h := by change 2*(k+1) ≤ 2*A*h; nlinarith
  have hs : h ≤ 2*d := by dsimp [h]; have := Nat.sqrt_le_self d; omega
  have hs2 : h*h ≤ 4*d := by
    dsimp [h]; nlinarith [Nat.sqrt_le d, Nat.sqrt_le_self d]
  have dh : d≤d*h := Nat.le_mul_of_pos_right _ (by dsimp [h]; omega)
  have op : 2*prep+(2*k+2)*step ≤ 2*(k+2)*(prep+step) := by nlinarith
  have scan : N*d ≤ (4*A)*d^3 := by
    calc
      N*d ≤ (2*A*h)*d := Nat.mul_le_mul_right d nh
      _ ≤ (2*A*(2*d))*d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ hs)
      _ = (4*A)*(d*d) := by ring
      _ ≤ (4*A)*d^3 := Nat.mul_le_mul_left _ (by nlinarith [Nat.le_mul_of_pos_right (d*d) hd])
  constructor
  · change 2*prep+(2*k+2)*step+N*d ≤ (100*A)*d^3
    calc
      _ ≤ (96*A)*d^3+(4*A)*d^3 := Nat.add_le_add (op.trans bound) scan
      _ = _ := by ring
  · change 9*d+3+h*d+(N+1)*(h*h)+1 ≤ (18+8*A)*d*h
    have cap := Nat.mul_le_mul_left (N+1) hs2
    have slots := Nat.mul_le_mul_right (4*d) nh
    nlinarith

end ANTLocal.Ch20.FastFactor
end
