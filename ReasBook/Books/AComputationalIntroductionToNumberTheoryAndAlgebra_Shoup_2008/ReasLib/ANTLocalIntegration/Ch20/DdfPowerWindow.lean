/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfSquareWindows
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine Polynomial

private structure SquarePorts {F : Type*} (s : State F) (d : ℕ) : Prop where
  width : s.naturals 17=d
  acc : s.naturals 18=3*d+1
  work : s.naturals 19=5*d+1
  scratch : s.naturals 20=9*d+1

private theorem selection_ports {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q mask : ℕ) (ready : PowerRegs (run code input time) d q mask)
    (fetch : ∀ k<14, code[entry+k]?=(powerHead entry)[k]?)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (pos : mask≠0) :
    let z:=run code input (time+12)
    let src:= if (q/mask)%2=0 then 2*d+1 else d+1
    z.pc=entry+14 ∧ z.status=.running ∧ z.fields=(run code input time).fields ∧
      SquarePorts z d ∧ z.naturals 8=d ∧ z.naturals 9=4*d+1 ∧ z.naturals 10=src ∧
      z.naturals 11=5*d+1 ∧ z.naturals 12=7*d+1 := by
  have e0 : code[entry]?=some (.natConst 7 0) := by simpa [powerHead] using fetch 0 (by decide)
  have e1 : code[entry+1]?=some (.branchNatEq 15 7 (entry+147) (entry+2)) := by rw [fetch 1 (by decide)]; rfl
  have e2 : code[entry+2]?=some (.natConst 13 2) := by rw [fetch 2 (by decide)]; rfl
  have e3 : code[entry+3]?=some (.natDiv 16 14 15) := by rw [fetch 3 (by decide)]; rfl
  have e4 : code[entry+4]?=some (.natMod 16 16 13) := by rw [fetch 4 (by decide)]; rfl
  have e5 : code[entry+5]?=some (.branchNatEq 16 7 (entry+6) (entry+8)) := by rw [fetch 5 (by decide)]; rfl
  have e6 : code[entry+6]?=some (.natAdd 10 22 7) := by rw [fetch 6 (by decide)]; rfl
  have e7 : code[entry+7]?=some (.jump (entry+10)) := by rw [fetch 7 (by decide)]; rfl
  have e8 : code[entry+8]?=some (.natAdd 10 21 7) := by rw [fetch 8 (by decide)]; rfl
  have e9 : code[entry+9]?=some (.jump (entry+10)) := by rw [fetch 9 (by decide)]; rfl
  have e10 : code[entry+10]?=some (.natAdd 8 17 7) := by rw [fetch 10 (by decide)]; rfl
  have e11 : code[entry+11]?=some (.natAdd 9 23 7) := by rw [fetch 11 (by decide)]; rfl
  have e12 : code[entry+12]?=some (.natAdd 11 19 7) := by rw [fetch 12 (by decide)]; rfl
  have e13 : code[entry+13]?=some (.natAdd 12 24 7) := by rw [fetch 13 (by decide)]; rfl
  by_cases digit : (q/mask)%2=0
  all_goals
    simp only [run]
    simp [step,pc,running,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,nextNat,
      ready.exp,ready.mask,ready.width,ready.pick,ready.base,ready.one,ready.work,ready.out,
      pos,digit,Nat.add_assoc]
    exact ⟨ready.width,ready.acc,ready.work,ready.scratch⟩

private theorem square_ports {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d : ℕ) (ports : SquarePorts (run code input time) d)
    (fetch : ∀ k<8,code[entry+26+k]?=powerSquareSetup[k]?)
    (pc : (run code input time).pc=entry+26) (running : (run code input time).status=.running) :
    let z:=run code input (time+8)
    z.pc=entry+34 ∧ z.status=.running ∧ z.fields=(run code input time).fields ∧
      z.naturals 8=d ∧ z.naturals 0=d ∧ z.naturals 4=0 ∧ z.naturals 9=3*d+1 ∧
      z.naturals 10=3*d+1 ∧ z.naturals 11=5*d+1 ∧ z.naturals 5=9*d+1 := by
  have e0 : code[entry+26]?=some (.natConst 7 0) := by rw [fetch 0 (by decide)]; rfl
  have e1 : code[entry+27]?=some (.natAdd 8 17 7) := by rw [fetch 1 (by decide)]; rfl
  have e2 : code[entry+28]?=some (.natAdd 0 17 7) := by rw [fetch 2 (by decide)]; rfl
  have e3 : code[entry+29]?=some (.natConst 4 0) := by rw [fetch 3 (by decide)]; rfl
  have e4 : code[entry+30]?=some (.natAdd 9 18 7) := by rw [fetch 4 (by decide)]; rfl
  have e5 : code[entry+31]?=some (.natAdd 10 18 7) := by rw [fetch 5 (by decide)]; rfl
  have e6 : code[entry+32]?=some (.natAdd 11 19 7) := by rw [fetch 6 (by decide)]; rfl
  have e7 : code[entry+33]?=some (.natAdd 5 20 7) := by rw [fetch 7 (by decide)]; rfl
  simp only [run]
  simp [step,pc,running,e0,e1,e2,e3,e4,e5,e6,e7,nextNat,
    ports.width,ports.acc,ports.work,ports.scratch,Nat.add_assoc]

private theorem square_fetch (code : Program) (entry : ℕ)
    (fetch : ∀ k<147, code[entry+k]?=(modularPowerCode entry)[k]?) :
    (∀ k<14,code[entry+k]?=(powerHead entry)[k]?) ∧
    (∀ k<12,code[entry+14+k]?=(moveBanksCode (entry+14))[k]?) ∧
    (∀ k<8,code[entry+26+k]?=powerSquareSetup[k]?) ∧
    (∀ k<18,code[entry+34+k]?=(schoolbookMulCode (entry+34))[k]?) := by
  have part (offset count k : ℕ) (hk : k<count) (endBound : offset+count≤147) :
      code[(entry+offset)+k]?=(((modularPowerCode entry).drop offset).take count)[k]? := by
    rw [Nat.add_assoc,fetch _ (by omega),List.getElem?_take_of_lt hk,List.getElem?_drop]
  have hd (k : ℕ) (hk : k<14) : code[entry+k]?=(powerHead entry)[k]? :=
    part 0 14 k hk (by decide)
  have mv (k : ℕ) (hk : k<12) : code[entry+14+k]?=(moveBanksCode (entry+14))[k]? :=
    part 14 12 k hk (by decide)
  have sq (k : ℕ) (hk : k<8) : code[entry+26+k]?=powerSquareSetup[k]? :=
    part 26 8 k hk (by decide)
  have load (k : ℕ) (hk : k<18) : code[entry+34+k]?=(schoolbookMulCode (entry+34))[k]? :=
    part 34 18 k hk (by decide)
  exact ⟨hd,mv,sq,load⟩

attribute [local irreducible] run step

set_option maxHeartbeats 800000 in
/-- At a fixed time inside each complete binary digit, the verified
modular-power loop calls schoolbook multiplication on two actual copies
of the current accumulator. -/
theorem power_digit_square_window {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q mask : ℕ) (f h x : F[X])
    (fetch : ∀ k<147, code[entry+k]?=(modularPowerCode entry)[k]?)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q mask) (pos : mask≠0)
    (banks : PowerBanks (run code input time) d f h x) :
    Nonempty (SquareWindow code input x d (time+12+2+10*d+1+8)) := by
  let src:=if (q/mask)%2=0 then 2*d+1 else d+1
  obtain ⟨hd,mv,sq,load⟩ := square_fetch code entry fetch
  obtain ⟨p1,s1,f1,ps,sz,dst,sr,c1,c2⟩ := selection_ports code input time entry d q mask regs hd pc running pos
  have layout : src+d≤4*d+1 ∨ src=7*d+1 := by
    left;dsimp [src];split <;> omega
  obtain ⟨p2,s2,_,_,_,_,_,fr,nat⟩ := moveBanks_correct code input (time+12) (entry+14)
    d (4*d+1) src (5*d+1) (7*d+1) mv p1 s1 sz dst sr c1 c2 (by omega) (by omega) layout
  let delta:=time+12+2+10*d+1
  have ports : SquarePorts (run code input delta) d :=
    ⟨(nat 17 (by decide)).trans ps.width,(nat 18 (by decide)).trans ps.acc,
     (nat 19 (by decide)).trans ps.work,(nat 20 (by decide)).trans ps.scratch⟩
  obtain ⟨p3,s3,f3,r⟩ := square_ports code input delta entry d ports sq p2 s2
  have acc (i : Fin d) : (run code input (delta+8)).fields (3*d+1+i.val)=x.coeff i.val := by
    have := i.isLt
    exact (congrFun f3 _).trans ((fr (3*d+1+i.val) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))).trans ((congrFun f1 _).trans (banks.acc i i.isLt)))
  exact ⟨⟨entry+34,3*d+1,3*d+1,5*d+1,9*d+1,load,p3,s3,r,by omega,by omega,by omega,acc,acc⟩⟩

end ANTLocal.Ch20.DdfFullSweepLower
