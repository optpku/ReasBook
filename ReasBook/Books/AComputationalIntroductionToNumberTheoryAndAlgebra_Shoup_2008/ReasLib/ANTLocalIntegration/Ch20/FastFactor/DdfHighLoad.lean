/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusDdf
import Mathlib.Tactic

/-! The DDF table producer starts above the reserved output and both reader banks.
The source address is calculated from the live degree and both block widths. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial EdFComplexity ANTLocal.Computation EDFMachine FrobeniusMachine
open Berlekamp Berlekamp.B2Machine

def ddfHighPorts : List NatCommand :=
  [.constant 741 13, .mul 741 741 17, .constant 742 11, .add 741 741 742,
   .add 742 17 63, .add 743 85 700, .mul 742 743 742, .add 741 741 742]

def highDdfCode (e : ℕ) : Program :=
  controlCode ddfHighPorts ++ (frobeniusLoadFrom true (e+8) ++ frobeniusDdfCode (e+50))

attribute [local irreducible] FieldRAM.run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem high_ddf_run {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : DdfLoop F)
    (P : Program) (I : FieldRAM.Input F) (t e : ℕ) (s : State F)
    (loc : Placed P e (highDdfCode e)) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (pc : s.pc=e) (live : s.status=.running) (count : s.naturals 700=D.f.natDegree.sqrt+2)
    (one : s.naturals 63=1) (width : s.naturals 85=D.f.natDegree.sqrt+1)
    (regs : PowerRegs s D.f.natDegree (Fintype.card F) 0)
    (banks : PowerBanks s D.f.natDegree D.f (X%ₘD.f) ((X^(Fintype.card F))%ₘD.f))
    (empty : ∀ i, 9*D.f.natDegree+3 ≤ i → s.fields i=0) :
    ∃ ticks L, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
               z.status=.done ∧ factorizationOutput (FieldRAM.readOutput z) L ∧ distinctDegreeDecomposition D.f L ∧
               z.fieldOps ≤ s.fieldOps+272*D.f.natDegree^3 ∧
               z.fieldSpace ≤ max s.fieldSpace (74*D.f.natDegree*(Nat.sqrt D.f.natDegree+1)) := by
  let d := D.f.natDegree
  let h := d.sqrt+1
  let w := canonicalDdfLayout d D.degree_pos
  let q := Fintype.card F
  let xq := ((X : F[X])^q)%ₘD.f
  let src := w.cap+2
  let p := src+h*d
  let temp := p+(w.m+1)*(h*h)
  let u := controlState ddfHighPorts s
  obtain ⟨ports,rest⟩ := placed_append loc
  obtain ⟨load,ddf⟩ := placed_append rest
  have prep : DetPath P s u 8 := control_run P e ddfHighPorts s ports pc live
  have go : u.pc=e+8 := (controlledState_frame ddfHighPorts s).1.trans (by rw [pc];rfl)
  have kept (i : ℕ) (hi : i<741) : u.naturals i=s.naturals i := by
    simp [u,ddfHighPorts,controlState,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne (show i≠741 by omega),Function.update_of_ne (show i≠742 by omega),
      Function.update_of_ne (show i≠743 by omega)]
  have cap : w.cap=13*d+11+(h+w.m)*(d+1) := by
    simp only [TableLayout.cap,TableLayout.B,TableLayout.A,TableLayout.n,DdfMachine.factorFieldBase,
      canonicalDdfLayout,w,h,show d.sqrt+2-1=d.sqrt+1 by omega,Nat.add_mul]
    omega
  have addr : u.naturals 741=w.cap := by
    rw [cap]
    simp [u,controlState,ddfHighPorts,NatCommand.apply,NatCommand.effect,regs.width,one,width,count,
      w,canonicalDdfLayout,d,h]
  have base : 9*d+3 ≤ w.cap+2 := by rw [cap];omega
  have fit : d≤h*h := (Nat.lt_succ_sqrt d).le
  have notOne : D.f≠1 := fun eq => by have deg := D.degree_pos;simp [eq] at deg
  have low := natDegree_modByMonic_lt (X : F[X]) D.monic notOne
  have small := natDegree_modByMonic_lt ((X : F[X])^q) D.monic notOne
  have im : AdjoinRoot.mk D.f xq=AdjoinRoot.root D.f^q := by
    rw [show AdjoinRoot.mk D.f xq=AdjoinRoot.mk D.f ((X : F[X])^q) from
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),map_pow,AdjoinRoot.mk_X]
  have r : PowerRegs u d q 0 := ⟨(kept _ (by decide)).trans regs.exp,(kept _ (by decide)).trans regs.mask,
    (kept _ (by decide)).trans regs.width,(kept _ (by decide)).trans regs.acc,(kept _ (by decide)).trans regs.work,
    (kept _ (by decide)).trans regs.scratch,(kept _ (by decide)).trans regs.base,(kept _ (by decide)).trans regs.one,
    (kept _ (by decide)).trans regs.pick,(kept _ (by decide)).trans regs.out⟩
  have ub : PowerBanks u d D.f (X%ₘD.f) xq :=
    ⟨banks.modulus,banks.base,banks.unit,banks.acc,banks.workZero,banks.outZero⟩
  obtain ⟨v,z,path,ready,args,rows,free,noFee,room⟩ := frobenius_load_from P true (e+8) w.m h q w.cap
    D.f (X%ₘD.f) xq u load go live ((kept _ (by decide)).trans count) ((kept _ (by decide)).trans width)
    r ub low fit addr base empty
  have loaded := RadicalProduct.advance_path I (prep.trans path) (t:=t) entry
  have endLoc : Placed P (e+50) (frobeniusDdfCode (e+50)) := by
    change Placed P (e+8+42) _ at ddf
    simpa only [Nat.add_assoc,Nat.reduceAdd] using ddf
  obtain ⟨n,L,halt,out,correct,fee,mem⟩ := frobenius_ddf_run D P I (t+(8+v)) (e+50) src p temp xq w rfl small im
    endLoc z loaded (by simpa only [Nat.add_assoc,Nat.reduceAdd] using ready) args rows free (by dsimp [src];omega)
    (by dsimp [src];omega) rfl rfl
  refine ⟨8+v+n,L,?_⟩
  dsimp only; rw [← Nat.add_assoc t]
  refine ⟨halt,out,correct,?_,?_⟩
  · change z.fieldOps=s.fieldOps at noFee
    simpa only [noFee] using fee
  · have cb := w.space_bound (show w.m≤2*(w.degree.sqrt+1) by dsimp [w,canonicalDdfLayout];omega)
    change w.cap≤40*d*h at cb
    have positive := D.degree_pos
    change 0<d at positive
    have unit : d≤d*h := by dsimp [h];nlinarith
    have tw : 2≤2*d*h := by nlinarith
    have sz : p+d≤74*d*h := by dsimp [p,src];rw [Nat.mul_comm h d];nlinarith
    exact mem.trans (max_le (room.trans (max_le_max_left _ sz)) (le_max_right ..))

end ANTLocal.Ch20.FastFactor
