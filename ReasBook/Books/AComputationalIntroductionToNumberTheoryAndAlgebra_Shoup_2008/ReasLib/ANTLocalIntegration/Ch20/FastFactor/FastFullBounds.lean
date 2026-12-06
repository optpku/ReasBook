/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FastBandEntry
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff CantorZassenhaus CantorZassenhaus.Agenda

theorem RadicalDdfResult.expand {F : Type*} [Field F] [Fintype F] {body : FieldRAM.Program} {f : F[X]}
    {A K M e go back : ℕ} {s z : State F} {book bands : List (F[X]×ℕ)} {fuel : ℕ}
    (x : RadicalDdfResult body f A K e go back s z book bands fuel) (inc : K≤M) :
    RadicalDdfResult body f A M e go back s z book bands fuel :=
  ⟨x.split,x.preserved,x.classified,x.output,x.halt,x.bank,
    x.cost.trans (Nat.mul_le_mul_right _ inc),
    x.space.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ inc)) _)⟩

def factorConstant (A M : ℕ) := 2000000+64*(A+M)

theorem fast_space_budget (A M d : ℕ) (pos : 0<d) :
    capacity (fastRoom A M d) d≤factorConstant A M*d*(d.sqrt+1) := by
  let h:=d.sqrt+1
  have H : 1≤h := Nat.succ_pos _
  have sp : d+1≤2*d := by omega
  have lift : 8*fastRoom A M d+400000 ≤ (8*(A+M+1)+400000)*h := by
    dsimp [fastRoom,h];ring_nf;omega
  have a := Nat.mul_le_mul lift sp
  have t := Nat.mul_le_mul_left 2 a
  apply t.trans
  dsimp only [factorConstant,h]
  ring_nf;omega

theorem fast_cost_budget (A B M d r L : ℕ) (bm : B≤M) (rd : r≤d) (pos : 0<d) :
    (A*(d^2+d*L)+4*(d+1)^2)+(M*(r^3+r^2*L))+
      (B*(8*r^3+r^2*L)+Tag.postCharge d) ≤ factorConstant A M*(d^3+d^2*L) := by
  let T:=d^3+d^2*L
  have small : d≤d^2 := by nlinarith only [Nat.mul_le_mul_left d pos]
  have square : d^2≤d^3 := by nlinarith only [Nat.mul_le_mul_left (d^2) pos]
  have one : 1≤d := pos
  have scale : d^2+d*L ≤ T := Nat.add_le_add square (Nat.mul_le_mul_right L small)
  have sq : r^2*L≤d^2*L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rd 2)
  have cube : r^3≤d^3 := Nat.pow_le_pow_left rd 3
  have c1 := Nat.mul_le_mul_left A scale
  have c2 := Nat.mul_le_mul_left M (Nat.add_le_add cube sq)
  have c3 : B*(8*r^3+r^2*L)≤ M*(8*T) := Nat.mul_le_mul bm (by dsimp [T]; omega)
  have c4 : 4*(d+1)^2≤16*T := by dsimp [T];nlinarith only [square,small,one,Nat.zero_le (d^2*L)]
  have c5 : Tag.postCharge d≤5*T := by dsimp [Tag.postCharge,T];nlinarith only [square,Nat.zero_le (d^2*L)]
  change _≤factorConstant A M*T
  have c2' : M*(r^3+r^2*L)≤M*T := c2
  calc _ ≤ A*T+16*T+M*T+(M*(8*T)+5*T) := by omega
       _ ≤ factorConstant A M*T := by unfold factorConstant;ring_nf;omega

end ANTLocal.Ch20.FastFactor
