/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PaddedTransfer
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.FixedBank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ProbeCall
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Checkpoint
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.MultiplicityTest
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Handoff Polynomial

def layout : List NatCommand := [.constant 113 0,.constant 115 1,.add 101 35 113,.add 103 41 41,
  .add 105 37 113,.add 107 39 113,.constant 109 4,.constant 111 2]
def ports : List NatCommand := [.add 16 31 113,.add 18 33 113,.add 20 41 113,.add 22 39 113,
  .add 10 41 39,.add 10 10 115,.add 24 10 115]
def code (e resume : ℕ) : Program := controlCode layout ++ (PaddedTransfer.code (e+8) ++
  (controlCode ports ++ bankCode (e+25) resume (RandomFieldRAM.deterministicCode MultiplicityProbe.callable)))

structure Inputs {F : Type*} [Field F] (d B A n w U : ℕ) (a p : F[X]) (s : State F) : Prop where
  dReg : s.naturals 31=d
  factorReg : s.naturals 33=B
  blockReg : s.naturals 35=A
  nReg : s.naturals 37=n
  widthReg : s.naturals 39=w
  tempReg : s.naturals 41=U
  block : ∀ i<n,s.fields (A+4*i)=a.coeff i
  factor : ∀ i<d,s.fields (2*(B+i))=p.coeff i

def controlFrame {F : Type*} (s z : State F) : Prop :=
  ∀ x, 28 ≤ x → (x<101 ∨ 115<x) → z.naturals x=s.naturals x

open scoped Classical in
/-- A stored square-free block is padded into reusable even workspace, tested
against the packed irreducible, and returned with a divisibility bit in cell 26.
The remaining factor list and every odd coefficient survive the subcall. -/
theorem test {F : Type*} [Field F] [Fintype F] (P : Program) (e resume cap d B A n w U : ℕ) (a p : F[X])
    (s : State F) (loc : Placed P e (code e resume)) (pc : s.pc=e) (live : s.status=.running)
    (finite : FiniteMemory s) (fit : s.fieldSpace≤2*cap) (cfg : Inputs d B A n w U a p s)
    (monic : p.Monic) (deg : p.natDegree=d) (len : a.natDegree+1=n) (dw : d≤w) (nw : n≤w)
    (low : B+d+1≤U) (odd : A%2=1) (srcSpace : A+4*w+1≤2*cap) (room : U+w+3≤cap) :
    ∃ k z, DetPath P s z k ∧ z.pc=resume ∧ z.status=.running ∧
      z.naturals 26=(if p∣a then 1 else 0) ∧ controlFrame s z ∧
      (∀ i, z.fields (2*i+1)=s.fields (2*i+1)) ∧
      (∀ i, i<U → z.fields (2*i)=s.fields (2*i)) ∧
      z.fieldOps≤s.fieldOps+(2*d*(w-d)+d) ∧ z.fieldSpace≤2*cap := by
  classical
  obtain ⟨l0,more⟩ := placed_append loc
  obtain ⟨l1,more⟩ := placed_append more
  obtain ⟨l2,l3⟩ := placed_append more
  let t := controlState layout s
  have init : DetPath P s t 8 := control_run P e layout s l0 pc live
  have ready : PaddedTransfer.At (e+8) A (2*U) n w 4 2 t := by
    constructor <;> simp [t,layout,controlState,NatCommand.apply,NatCommand.effect,pc,live,
      PaddedTransfer.src,PaddedTransfer.dst,PaddedTransfer.ndata,PaddedTransfer.width,PaddedTransfer.srcStep,
      PaddedTransfer.dstStep,PaddedTransfer.zero,PaddedTransfer.one,cfg.blockReg,cfg.nReg,cfg.widthReg,cfg.tempReg] <;> omega
  obtain ⟨j,v,moved,endAt,frame,used,mem,data,untouched⟩ := PaddedTransfer.run P (e+8) A (2*U) n w 4 2
    t l1 ready (by decide) (by intro i j _ _;omega)
  have vframe (x) (h : x<101 ∨ 115<x) : v.naturals x=s.naturals x := by
    rw [frame _ (by unfold PaddedTransfer.src;omega) (by unfold PaddedTransfer.dst;omega)
      (by unfold PaddedTransfer.ndata;omega) (by unfold PaddedTransfer.width;omega)]
    simp (disch := omega) [t,layout,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  let u := controlState ports v
  have U0 : v.naturals 113=0 := endAt.z
  have U1 : v.naturals 115=1 := endAt.o
  have trans : DetPath P v u 7 := control_run P (e+18) ports v l2 endAt.pc endAt.live
  have path := init.trans (moved.trans trans)
  have urdy : u.pc=e+25 := by simp [u,ports,controlState,NatCommand.apply,endAt.pc]
  have fitU : u.fieldSpace≤2*cap := by
    change v.fieldSpace≤2*cap
    apply mem.trans
    change max s.fieldSpace (max (A+4*w+1) (2*U+2*w+1))≤2*cap
    omega
  let raw := RandomFieldRAM.deterministicCode MultiplicityProbe.callable
  obtain ⟨I,ilen,nat,field,subcall⟩ := restart_fixed P raw (e+25) resume cap u l3 urdy endAt.live
    (finite_after_path path finite) fitU
  have d31 : v.naturals 31=d := (vframe _ (by decide)).trans cfg.dReg
  have f33 : v.naturals 33=B := (vframe _ (by decide)).trans cfg.factorReg
  have w39 : v.naturals 39=w := (vframe _ (by decide)).trans cfg.widthReg
  have u41 : v.naturals 41=U := (vframe _ (by decide)).trans cfg.tempReg
  have regs : (FieldRAM.initial I).naturals 8=d ∧ (FieldRAM.initial I).naturals 9=B ∧
      (FieldRAM.initial I).naturals 10=U ∧ (FieldRAM.initial I).naturals 11=w ∧
      (FieldRAM.initial I).naturals 5=U+w+1 ∧ (FieldRAM.initial I).naturals 12=U+w+2 := by
    simp [nat,evenCell,u,ports,controlState,NatCommand.apply,NatCommand.effect,U0,U1,d31,f33,w39,u41]
  obtain ⟨hd,hB,hU,hw,hT,hS⟩ := regs
  have keep i (hi : i<U) : v.fields (2*i)=s.fields (2*i) :=
    untouched _ (fun _ _ => by omega)
  have dest (k : ℕ) (hk : k<w) : (FieldRAM.initial I).fields (U+k)=a.coeff k := by
    rw [field]
    change v.fields (2*(U+k))=_
    rw [show 2*(U+k)=2*U+2*k by omega,data _ hk]
    by_cases hn : k<n
    · rw [if_pos hn];exact cfg.block _ hn
    · rw [if_neg hn,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have src k (hi : k<d) : (FieldRAM.initial I).fields (B+k)=p.coeff k := by
    rw [field]
    change v.fields (2*(B+k))=_
    rw [keep _ (by omega)];exact cfg.factor _ hi
  have aw : a.degree<(w:ℕ) := Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show a.natDegree<w by omega))
  obtain ⟨fuel,stop,flag,charge,foot,bodyFrame,natFrame⟩ := MultiplicityProbe.call_run I d B U w
    (U+w+1) (U+w+2) a p hd hB hU hw hT hS monic deg aw dw low (by omega) (by omega) (by omega)
    (by omega) dest src
  let final := FieldRAM.run raw I fuel
  change final.status=.done at stop
  obtain ⟨q,z,called,finish⟩ := subcall fuel (by rw [stop];decide)
  refine ⟨_,z,path.trans called,?_,finish.live,(finish.nat 13).trans flag,?_,?_,?_,?_,?_⟩
  · have hh : z.pc=if final.status=.done then resume else phasePc (e+25) final.pc := finish.pc
    simpa only [stop,if_pos] using hh
  · intro x hx ctrl
    have uf : u.naturals x=s.naturals x := by
      simp (disch := omega) [u,ports,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,vframe x ctrl]
    rcases Nat.even_or_odd x with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [show i+i=evenCell i by unfold evenCell;omega] at uf ⊢
      exact (finish.nat _).trans ((natFrame _ (by omega)).trans ((nat _).trans uf))
    · rw [show 2*i+1=oddCell i by rfl] at uf ⊢
      exact (finish.keptNat _ (by omega)).trans uf
  · intro i
    exact (finish.keptField i).trans (untouched _ (fun _ _ => by dsimp [oddCell];omega))
  · intro i hi
    exact (finish.field i).trans ((bodyFrame i (by omega) (by omega) (Or.inl hi)).trans
      ((field i).trans (keep i hi)))
  · have co := finish.cost
    change z.fieldOps=final.fieldOps+u.fieldOps at co
    change final.fieldOps≤_ at charge
    change v.fieldOps=s.fieldOps at used
    have prior : u.fieldOps=v.fieldOps := rfl
    omega
  · apply finish.space.trans
    change max (2*cap) (2*final.fieldSpace)≤_
    change final.fieldSpace≤_ at foot
    omega
end ANTLocal.Ch20.Berlekamp.MultiplicityTest
end
