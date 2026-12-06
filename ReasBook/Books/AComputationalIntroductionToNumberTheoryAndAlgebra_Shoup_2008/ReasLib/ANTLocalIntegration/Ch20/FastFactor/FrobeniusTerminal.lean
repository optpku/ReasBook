/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusBody
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableOutput
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B2Machine

def emptyTablePorts : List NatCommand := [.constant 22 0,.constant 23 64,.constant 1 0]

def tableDispatchCode (e : ℕ) : Program :=
  [det (.branchNatEq 700 63 (e+1) (e+5))] ++
    (controlCode emptyTablePorts ++ ([det (.jump (e+538))] ++ frobeniusBodyCode (e+5)))

def frobeniusTerminalCode (e : ℕ) : Program :=
  tableDispatchCode e ++ deterministic (tableOutputCode (e+538))

private theorem dense_list_bound {F : Type*} [Field F] (d : ℕ) (ps : List F[X])
    (low : ∀ g∈ps, g.natDegree<d) : (ps.map polynomialCoefficients).flatten.length ≤ ps.length*d := by
  induction ps with
  | nil => simp
  | cons f ps ih =>
    have head := low f (by simp)
    have tail := ih (fun g hg => low g (by simp [hg]))
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have len : (polynomialCoefficients f).length=f.natDegree+1 := by simp [polynomialCoefficients]
    omega

theorem frobenius_output_bound {F : Type*} [Field F] [Fintype F] (A m : ℕ) (f : F[X])
    (hm : f.Monic) (hd : 0<f.natDegree) (mBound : m ≤ A*(f.natDegree.sqrt+1)) :
    let ps := composeTables f ((X^(Fintype.card F))%ₘf) m
    (ps.map polynomialCoefficients).flatten.length ≤ (18+8*A)*f.natDegree*(f.natDegree.sqrt+1) := by
  let d := f.natDegree
  let h := d.sqrt+1
  let ps := composeTables f ((X^(Fintype.card F))%ₘf) m
  have specification := (frobenius_rows_spec f m hm).2
  have low (g : F[X]) (hg : g∈ps) : g.natDegree<d := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have small := (specification ⟨i,hi⟩).1
    change ps[i].degree<f.degree at small
    by_cases z : ps[i]=0
    · simpa [z,d] using hd
    · rw [degree_eq_natDegree z,degree_eq_natDegree hm.ne_zero] at small
      exact_mod_cast small
  have len : ps.length = 2*(m-1) := by simp [ps,composeTables]; omega
  change m≤A*h at mBound
  apply (dense_list_bound d ps low).trans
  rw [len]
  change 2*(m-1)*d ≤ (18+8*A)*d*h
  have nb : 2*(m-1) ≤ 2*A*h := by
    have l : m-1≤A*h := by omega
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 l
  exact (Nat.mul_le_mul_right d nb).trans (by nlinarith)

set_option maxRecDepth 8192 in
/-- Execute the entire post-power program for all positive m. The empty table joins the
same real output protocol as both nonempty Frobenius tables. -/
theorem frobenius_terminal_run {F : Type*} [Field F] [Fintype F] (P : Program) (I : FieldRAM.Input F)
    (t e m A : ℕ) (f : F[X]) (hm : f.Monic) (hd : 0<f.natDegree) (mpos : 0<m)
    (mBound : m ≤ A*(f.natDegree.sqrt+1)) (s : State F)
    (loc : Placed P e (frobeniusTerminalCode e))
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (pc : s.pc=e) (live : s.status=.running) (count : s.naturals 700=m)
    (one : s.naturals 63=1) (block : s.naturals 85=f.natDegree.sqrt+1)
    (reg : PowerRegs s f.natDegree (Fintype.card F) 0)
    (banks : PowerBanks s f.natDegree f (X%ₘf) ((X^(Fintype.card F))%ₘf))
    (empty : ∀ j, 9*f.natDegree+3 ≤ j → s.fields j=0) :
    let ps := composeTables f ((X^(Fintype.card F))%ₘf) m
    let widths := ps.map (fun g => g.natDegree+1)
    let coefficients := (ps.map polynomialCoefficients).flatten
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             z.status=.done ∧ FieldRAM.readOutput z=⟨widths,coefficients⟩ ∧
             z.fieldOps ≤ s.fieldOps+(100*A)*f.natDegree^3 ∧
             z.fieldSpace ≤ max s.fieldSpace ((18+8*A)*f.natDegree*(f.natDegree.sqrt+1)) := by
  let raw := RandomFieldRAM.deterministicCode P
  let ps := composeTables f ((X^(Fintype.card F))%ₘf) m
  let ns := ps.map (fun g => g.natDegree+1)
  let fs := (ps.map polynomialCoefficients).flatten
  obtain ⟨dispatch,output⟩ := placed_append loc
  obtain ⟨guard,rest⟩ := placed_append dispatch
  obtain ⟨ports,rest⟩ := placed_append rest
  obtain ⟨jump_,body⟩ := placed_append rest
  have len : (tableDispatchCode e).length=538 := by
    simp only [tableDispatchCode,List.length_append,List.length_cons,List.length_nil,
      controlCode,List.length_map,emptyTablePorts]
    have lbody : (frobeniusBodyCode (e+5)).length=533 := by
      rw [frobeniusBodyCode,List.length_append]
      have a : (frobeniusLoadCode (e+5)).length=42 := rfl
      have b : (batchOutputCode (e+5+42)).length=491 := by
        rw [batchOutputCode,List.length_append,List.length_append]
        have c : (frobeniusBatchCode (e+5+42)).length=454 := by
          rw [frobeniusBatchCode,List.length_append,List.length_append]
          rfl
        rw [c]; rfl
      rw [a,b]
    omega
  have pout : Placed P (e+538) (deterministic (tableOutputCode (e+538))) := by simpa only [len] using output
  have floc (i) (hi : i<36) : raw[(e+538)+i]? = (tableOutputCode (e+538))[i]? := by
    have less : i<(tableOutputCode (e+538)).length := by exact hi
    rw [List.getElem?_eq_getElem less]; exact det_fetch (placed_det pout (List.getElem?_eq_getElem less))
  have cond := eq_branch_run P s
    (show P[e]?=some (det (.branchNatEq 700 63 (e+1) (e+5))) from guard 0 (by simp)) pc live
  have staged : ∃ k z, FieldRAM.run raw I (t+k)=z ∧ z.pc=e+538 ∧ z.status=.running ∧
      z.naturals 22=ns.length ∧ z.naturals 23=ns.length+64 ∧ z.naturals 1=fs.length ∧
      (∀ i (hi : i<ns.length),z.naturals (ns.length+64+2+i)=ns[i]) ∧
      (∀ i (hi : i<fs.length),z.fields i=fs[i]) ∧
      z.fieldOps ≤ s.fieldOps+(100*A)*f.natDegree^3 ∧
      z.fieldSpace ≤ max s.fieldSpace ((18+8*A)*f.natDegree*(f.natDegree.sqrt+1)) := by
    by_cases isOne : m=1
    · rw [if_pos (count.trans (isOne.trans one.symm))] at cond
      let a : State F := {s with pc:=e+1}
      let u := controlState emptyTablePorts a
      have prep : DetPath P a u 3 := control_run P _ emptyTablePorts a ports rfl live
      have pcU : u.pc=e+4 := by simp [u,a,emptyTablePorts,controlState,NatCommand.apply,Nat.add_assoc]
      have jmp := jump_run P u (show P[e+4]?=some (det (.jump (e+538))) from jump_ 0 (by simp)) pcU live
      have actual := RadicalProduct.advance_path I (cond.trans (prep.trans jmp)) (t:=t) entry
      have no : ps=[] := by simp [ps,isOne,composeTables]
      have nNil : ns=[] := by simp [ns,no]
      have fNil : fs=[] := by simp [fs,no]
      refine ⟨5,_,actual,rfl,live,?_,?_,?_,?_,?_,?_,le_max_left ..⟩
      · simp [u,a,emptyTablePorts,controlState,NatCommand.apply,NatCommand.effect,nNil]
      · simp [u,a,emptyTablePorts,controlState,NatCommand.apply,NatCommand.effect,nNil]
      · simp [u,a,emptyTablePorts,controlState,NatCommand.apply,NatCommand.effect,fNil]
      · intro i hi; simp [nNil] at hi
      · intro i hi; simp [fNil] at hi
      · change s.fieldOps ≤ _; omega
    · obtain ⟨k,mEq⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
      have ne : s.naturals 700≠s.naturals 63 := by rw [count,one]; exact isOne
      rw [if_neg ne] at cond
      let u : State F := {s with pc:=e+5}
      have actual : FieldRAM.run raw I (t+1)=u := RadicalProduct.advance_path I cond entry
      have bLoc : Placed P (e+5) (frobeniusBodyCode (e+5)) := by
        change Placed P (e+1+3+1) _ at body; simpa only [Nat.add_assoc,Nat.reduceAdd] using body
      have regU : PowerRegs u f.natDegree (Fintype.card F) 0 :=
        ⟨reg.exp,reg.mask,reg.width,reg.acc,reg.work,reg.scratch,reg.base,reg.one,reg.pick,reg.out⟩
      have banksU : PowerBanks u f.natDegree f (X%ₘf) ((X^(Fintype.card F))%ₘf) :=
        ⟨banks.modulus,banks.base,banks.unit,banks.acc,banks.workZero,banks.outZero⟩
      obtain ⟨b, pcZ,liveZ,num,base,fieldLen,ws,vals,fee,size⟩ :=
        frobenius_body_run P I (t+1) (e+5) k A f hm hd (mEq ▸ mBound) u bLoc actual
          rfl live (count.trans mEq) block regU banksU empty
      let z := FieldRAM.run raw I (t+1+b)
      have nz : ns.length=ps.length := by simp [ns]
      refine ⟨1+b,z,by rw [← Nat.add_assoc],pcZ.trans (by omega),liveZ,?_,?_,?_,?_,?_,fee,size⟩
      · rw [nz]; simpa only [ps,mEq] using num
      · rw [nz]; simpa only [ps,mEq] using base
      · simpa only [fs,ps,mEq] using fieldLen
      · intro i hi
        have inP : i<ps.length := hi.trans_eq nz
        have inP' : i<(composeTables f ((X^(Fintype.card F))%ₘf) (k+2)).length := by simpa only [ps,mEq] using inP
        simpa only [ns,ps,mEq,List.length_map,List.getElem_map] using ws i inP'
      · intro i hi
        have hin : i<((composeTables f ((X^(Fintype.card F))%ₘf) (k+2)).map polynomialCoefficients).flatten.length :=
          by simpa only [fs,ps,mEq] using hi
        simpa only [fs,ps,mEq] using vals i hin
  obtain ⟨k,z,atZ,zpc,go,n,b,l,directory,data,spent,room⟩ := staged
  obtain ⟨halt,out,fee,space⟩ := table_output_run raw I (t+k) (e+538) ns fs z atZ floc zpc go
    n b l directory data
  refine ⟨k+4+ANTLocal.Ch20.DdfMachine.serializationFuel ns.length,?_⟩
  dsimp only
  rw [show t+(k+4+ANTLocal.Ch20.DdfMachine.serializationFuel ns.length)=
      t+k+4+ANTLocal.Ch20.DdfMachine.serializationFuel ns.length by omega]
  refine ⟨halt,out,fee.le.trans spent,?_⟩
  rw [space]
  exact max_le room (le_max_of_le_right (frobenius_output_bound A m f hm hd mBound))

end ANTLocal.Ch20.FastFactor
end
