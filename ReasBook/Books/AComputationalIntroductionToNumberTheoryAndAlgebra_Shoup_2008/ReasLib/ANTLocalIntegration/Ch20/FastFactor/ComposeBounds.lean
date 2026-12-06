/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ComposeMachine
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

/-- Square blocks contain every coefficient of a reduced input. Two lists of m compositions
use at most a cubic number of charged operations. Consecutive banks occupy O(d m) cells. -/
theorem modular_compose_cost (d : ℕ) (hd : 0 < d) :
    let m := d.sqrt+1
    let fee := 4*d*d*m + m*(4*d*d+2*d*m)
    d < m*m ∧ fee ≤ 12*d*d*m ∧ 2*m*fee ≤ 96*d^3 ∧
      9*d+3+m*d+m*m+1 ≤ 18*d*m := by
  let m := d.sqrt+1
  change d < m*m ∧ _ ∧ _ ∧ _
  have pos : 1 ≤ m := Nat.le_add_left ..
  have small : m ≤ 2*d := by dsimp [m]; have := Nat.sqrt_le_self d; omega
  have sq : m*m ≤ 4*d := by
    dsimp [m]
    nlinarith [Nat.sqrt_le d, Nat.sqrt_le_self d]
  have one : d ≤ d*m := Nat.le_mul_of_pos_right d (by omega)
  have fee : 4*d*d*m + m*(4*d*d+2*d*m) ≤ 12*d*d*m := by
    have := Nat.mul_le_mul_left (2*d*m) small
    nlinarith
  refine ⟨Nat.lt_succ_sqrt d, fee, ?_, ?_⟩
  · calc
      2*m*(4*d*d*m + m*(4*d*d+2*d*m)) ≤ 2*m*(12*d*d*m) := Nat.mul_le_mul_left _ fee
      _ = 24*d*d*(m*m) := by ring
      _ ≤ 24*d*d*(4*d) := Nat.mul_le_mul_left _ sq
      _ = 96*d^3 := by ring
  · change 9*d+3+m*d+m*m+1 ≤ 18*d*m
    nlinarith

/-- The exercise allows an arbitrary fixed A in the number of requested powers.
The same square blocking works for every such list size, including its storage. -/
theorem table_composition_budget (A d count : ℕ) (hd : 0 < d)
    (bound : count ≤ A*(d.sqrt+1)) :
    let m := d.sqrt+1
    let fee := 4*d*d*m + m*(4*d*d+2*d*m)
    2*count*fee ≤ (96*A)*d^3 ∧
      18*d*m + 2*count*d ≤ (18+2*A)*d*m := by
  let m := d.sqrt+1
  let fee := 4*d*d*m + m*(4*d*d+2*d*m)
  obtain ⟨_, _, cubic, _⟩ := modular_compose_cost d hd
  change 2*count*fee ≤ (96*A)*d^3 ∧ 18*d*m+2*count*d ≤ (18+2*A)*d*m
  constructor
  · calc
      2*count*fee ≤ 2*(A*m)*fee :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
      _ = A*(2*m*fee) := by ring
      _ ≤ A*(96*d^3) := Nat.mul_le_mul_left _ cubic
      _ = _ := by ring
  · have lim := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 bound)
    change 2*count*d ≤ 2*(A*m)*d at lim
    nlinarith

/-- Compact instantiation of the physical kernel with square blocks and adjacent tables. -/
theorem modular_compose_compact {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e : ℕ) (f g b : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (smallG : g.natDegree < f.natDegree) (smallB : b.natDegree < f.natDegree)
    (loc : Placed P e (modularComposeCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s) :
    let d := f.natDegree
    let m := d.sqrt+1
    let src := 9*d+3
    let coef := src+m*d
    let temp := coef+m*m
    BabyAt s e src m f b 1 → ComposeArgs s src coef temp m m →
    (∀ i < m*m, s.fields (coef+i) = g.coeff i) →
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             z.pc = e+192 ∧ z.status = .running ∧
             (∀ i < d, z.fields (3*d+1+i) = ((g.comp b)%ₘf).coeff i) ∧
             z.fieldOps ≤ s.fieldOps + 12*d*d*m ∧ z.fieldSpace ≤ max s.fieldSpace (18*d*m) := by
  dsimp only
  intro start args coeffs
  let d := f.natDegree
  let m := d.sqrt+1
  obtain ⟨fit, cost, _, space⟩ := modular_compose_cost d hd
  obtain ⟨ticks, pc, live, _, data, _, fee, room⟩ :=
    modular_compose_run P I t e (9*d+3) (9*d+3+m*d) (9*d+3+m*d+m*m) m m f g b hm hd smallB
      (smallG.trans fit) loc s entry start args coeffs le_rfl le_rfl le_rfl
  refine ⟨ticks, pc, live, data, ?_, room.trans (max_le_max_left _ space)⟩
  rw [fee]
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left cost _

end ANTLocal.Ch20.FastFactor
end
