/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusTerminal
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B2Machine

/-- The complete tape is independent of the field, polynomial, A and requested table length. -/
def tablesWithPrefix (start : FieldRAM.Program) : Program :=
  deterministic start ++ frobeniusTerminalCode 186

theorem tablesWithPrefix_sites (start : FieldRAM.Program) (len : start.length=186) :
    (∀ i < start.length, (RandomFieldRAM.deterministicCode (tablesWithPrefix start))[0+i]?=start[i]?) ∧
    Placed (tablesWithPrefix start) 186 (frobeniusTerminalCode 186) := by
  have both : Placed (tablesWithPrefix start) 0 (deterministic start ++ frobeniusTerminalCode 186) := by
    intro j _; rw [Nat.zero_add]; rfl
  obtain ⟨first,rest⟩ := placed_append both
  refine ⟨?_,by simpa only [Nat.zero_add,deterministic,List.length_map,len] using rest⟩
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  exact det_fetch (placed_det first (List.getElem?_eq_getElem hi))

/-- Incorporate the actual startup costs into one input-independent constant. -/
theorem tables_budget_join (A d q baseOps baseSpace ops space : ℕ) (hd : 0<d)
    (price : baseOps=(if d=1 then 1 else 0)+q.size*(8*d*d)) (low : baseSpace≤9*d+3)
    (fee : ops≤baseOps+(100*A)*d^3) (room : space≤max baseSpace ((18+8*A)*d*(d.sqrt+1))) :
    ops≤(128*(A+1))*(d^3+d^2*q.size) ∧ space≤(128*(A+1))*d*(d.sqrt+1) := by
  let C := 128*(A+1)
  have c1 : 100*A+1≤C := by dsimp only [C]; omega
  have c2 : 8≤C := by dsimp only [C]; omega
  have c3 : 18+8*A≤C := by dsimp only [C]; omega
  have c12 : 12≤C := by dsimp only [C]; omega
  have one : 1≤d^3 := Nat.one_le_pow _ _ (by omega)
  have delta : (if d=1 then 1 else 0) ≤ 1 := by split <;> omega
  have dh : d≤d*(d.sqrt+1) := Nat.le_mul_of_pos_right _ (by omega)
  constructor
  · apply fee.trans
    rw [price]
    change _ ≤ C*(d^3+d^2*q.size)
    have a := Nat.mul_le_mul_right (d^3) c1
    have b := Nat.mul_le_mul_right (d^2*q.size) c2
    nlinarith
  · apply room.trans
    refine max_le ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c3))
    have cap := Nat.mul_le_mul_right (d*(d.sqrt+1)) c12
    change baseSpace ≤ C*d*(d.sqrt+1)
    nlinarith

/-- Turn a reached startup state into the bounded execution and the exact source
statements about exponent order, coefficient lists and canonical output widths. -/
theorem tables_after_startup {F : Type*} [Field F] [Fintype F] (P : Program)
    (A t m : ℕ) (f : F[X]) (hm : f.Monic) (hd : 0<f.natDegree) (mpos : 0<m)
    (mBound : m≤A*(f.natDegree.sqrt+1)) (loc : Placed P 186 (frobeniusTerminalCode 186)) :
    let q := Fintype.card F
    let d := f.natDegree
    let raw := RandomFieldRAM.deterministicCode P
    let I := polynomialInput [m,q] [f]
    let s := FieldRAM.run raw I t
    s.pc=186 → s.status=.running → s.naturals 700=m → s.naturals 63=1 →
    s.naturals 85=d.sqrt+1 → PowerRegs s d q 0 → PowerBanks s d f (X%ₘf) ((X^q)%ₘf) →
    s.fieldOps=(if d=1 then 1 else 0)+q.size*(8*d*d) → s.fieldSpace≤9*d+3 →
    (∀ j, 9*d+3≤j → s.fields j=0) →
    let exps := (List.range (m-1)).map (fun i => i+1) ++ (List.range (m-1)).map (fun i => (i+1)*m)
    ∃ (out : FieldRAM.Output F) (b : List F[X]), b.length=exps.length ∧
      out.naturals=b.map (fun g => g.natDegree+1) ∧ out.fields=(b.map polynomialCoefficients).flatten ∧
      (∀ i : Fin b.length, (b.get i).degree<f.degree ∧
        AdjoinRoot.mk f (b.get i)=AdjoinRoot.root f^(q^((exps[i.val]?).getD 0))) ∧
      FieldRAM.ComputesWithWorkspace raw I out ((128*(A+1))*(d^3+d^2*q.size))
        ((128*(A+1))*d*(d.sqrt+1)) := by
  dsimp only
  intro pc go count one width reg banks price baseSpace zero
  let d := f.natDegree
  let q := Fintype.card F
  let raw := RandomFieldRAM.deterministicCode P
  let I := polynomialInput [m,q] [f]
  let s := FieldRAM.run raw I t
  let ps := composeTables f ((X^q)%ₘf) m
  let out : FieldRAM.Output F := ⟨ps.map (fun g => g.natDegree+1),(ps.map polynomialCoefficients).flatten⟩
  obtain ⟨len,rows⟩ := frobenius_rows_spec f m hm
  obtain ⟨ticks,done_,read,paid,room⟩ :=
    frobenius_terminal_run P I t 186 m A f hm hd mpos mBound s loc rfl pc go count one width reg banks zero
  let z := FieldRAM.run raw I (t+ticks)
  obtain ⟨money,space⟩ := tables_budget_join A d q s.fieldOps s.fieldSpace z.fieldOps z.fieldSpace
      hd price baseSpace paid room
  exact ⟨out,ps,len,rfl,rfl,rows,t+ticks,z.fieldOps,z.fieldSpace,⟨done_,read,rfl,rfl⟩,money,
    space.trans (Nat.le_add_left ..)⟩

end ANTLocal.Ch20.FastFactor
end
