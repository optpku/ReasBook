/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddExponent
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.EDFMachine (TracePorts TraceMemory)
open ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.DdfMachine
namespace ANTLocal.Ch20.CantorZassenhaus
variable {F : Type*} [Field F] [Fintype F]

noncomputable def splitResidue (f a : F[X]) (q k : ℕ) : F[X] := (a^oddExponent q k) %ₘ f-1

theorem split_small (f a : F[X]) (d q k : ℕ) (m : f.Monic) (deg : f.natDegree=d) (hd : 0<d) :
    (splitResidue f a q k).natDegree<d := by
  have ne : f≠1 := fun h ↦ by rw [h,natDegree_one] at deg; omega
  have small := Polynomial.natDegree_modByMonic_lt (a^oddExponent q k) m ne
  apply (natDegree_sub_le ((a^oddExponent q k)%ₘ f) (1:F[X])).trans_lt
  exact max_lt (deg ▸ small) (by simpa using hd)

theorem split_congr (f a : F[X]) (q k : ℕ) :
    f ∣ (a^oddExponent q k-1)-splitResidue f a q k := by
  unfold splitResidue
  rw [show (a^oddExponent q k-1)-((a^oddExponent q k)%ₘ f-1)=a^oddExponent q k-(a^oddExponent q k)%ₘ f by ring]
  refine ⟨(a^oddExponent q k)/ₘf,?_⟩
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (modByMonic_add_div _ _).symm)

def oddPowerCode (e : ℕ) : Program :=
  exponentCode e ++ resetPowerCode (e+12) ++ modularPowerCode (e+43) ++ [.fieldSub 18 18 22]

theorem oddPower_length (e : ℕ) : (oddPowerCode e).length=191 := by rfl

private theorem at_succ (P : Program) (I : Input F) (t n : ℕ) :
    (step P)^[n] (run P I t)=run P I (t+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- Physical subtraction of one from the constant coefficient of the
modular power. No other polynomial coefficient is altered. -/
private theorem subtract_one (P : Program) (s : State F) (pos d : ℕ) (f a : F[X]) (q k : ℕ)
    (fetch : P[pos]?=some (.fieldSub 18 18 22)) (pc : s.pc=pos) (lv : s.status=.running)
    (r : PowerRegs s d (oddExponent q k) 0) (banks : PowerBanks s d f a ((a^oddExponent q k)%ₘ f)) (hd : 0<d) :
    let y:=step P s
    y.pc=pos+1 ∧ y.status=.running ∧ (∀ j,y.naturals j=s.naturals j) ∧
    (∀ i<d+1,y.fields i=f.coeff i) ∧ (∀ i<d,y.fields (3*d+1+i)=(splitResidue f a q k).coeff i) ∧
    (∀ x,9*d+3≤x → y.fields x=s.fields x) ∧
    y.fieldOps=s.fieldOps+1 ∧ y.fieldSpace≤max s.fieldSpace (9*d+3) := by
  have f0:=banks.acc 0 hd
  have u0:=banks.unit 0 hd
  simp only [Nat.add_zero,coeff_one_zero] at f0 u0
  dsimp only
  rw [step,if_neg (not_not_intro lv),pc,fetch]
  simp only [r.acc,r.one,f0,u0,nextField,touch,List.foldl_cons,List.foldl_nil]
  refine ⟨by rw [pc],lv,fun _ ↦ trivial,?_,?_,?_,trivial,?_⟩
  · intro i hi; rw [Function.update_of_ne (by omega : i≠3*d+1),banks.modulus i hi]
  · intro i hi
    by_cases zero : i=0
    · subst i; simp [splitResidue]
    · rw [Function.update_of_ne (by omega : 3*d+1+i≠3*d+1),banks.acc i hi]
      simp [splitResidue,coeff_one,zero]
  · intro x hx; exact Function.update_of_ne (by omega) ..
  · simp [Nat.max_le] <;> omega

structure powered (s y : State F) (exit d q k : ℕ) (f a : F[X]) : Prop where
  pc : y.pc=exit
  live : y.status=.running
  ports : TracePorts y d
  modulus : ∀ i<d+1,y.fields i=f.coeff i
  split : ∀ i<d,y.fields (3*d+1+i)=(splitResidue f a q k).coeff i
  regs : ∀ j,132≤j → y.naturals j=s.naturals j
  fields : ∀ x,9*d+3≤x → y.fields x=s.fields x
  cost : y.fieldOps=s.fieldOps+(oddExponent q k).size*(8*d*d)+1
  room : y.fieldSpace≤max s.fieldSpace (9*d+3)

attribute [local irreducible] run in
/-- A fresh EDF draw is raised to (q^k-1)/2 on the actual tape, and the
constant is subtracted in place for the following GCD. -/
theorem odd_power_run (code : Program) (input : Input F) (t entry d q k : ℕ) (f a : F[X])
    (fetch : ∀ j<191,code[entry+j]?=(oddPowerCode entry)[j]?)
    (pc : (run code input t).pc=entry) (live : (run code input t).status=.running)
    (rq : (run code input t).naturals 202=q) (rk : (run code input t).naturals 201=k)
    (ports : TracePorts (run code input t) d) (mem : TraceMemory (run code input t) d f a 0)
    (hm : f.Monic) (deg : f.natDegree=d) (hd : 0<d) (small : a.natDegree<d) (q3 : 3≤q) (hk : 0<k) :
    ∃ n, powered (run code input t) (run code input (t+n)) (entry+191) d q k f a := by
  let E:=oddExponent q k
  let t1:=t+(4*k+9)
  let t2:=t1+resetPowerFuel d E
  let t3:=t2+E.size*powerRoundFuel d+2
  let z:=run code input t3
  have ee (j : ℕ) (hj : j<12) : code[entry+j]?=(exponentCode entry)[j]? := by
    rw [fetch j (by omega)]; simp only [oddPowerCode,List.append_assoc,List.getElem?_append_left (show j<(exponentCode entry).length from hj)]
  have ff (j : ℕ) (hj : j<31) : code[(entry+12)+j]?=(resetPowerCode (entry+12))[j]? := by
    rw [Nat.add_assoc,fetch (12+j) (by omega)]
    simp only [oddPowerCode,List.append_assoc,List.getElem?_append_right (show (exponentCode entry).length≤12+j by change 12≤12+j; omega)]
    change (_++_)[12+j-12]?=_
    rw [Nat.add_sub_cancel_left,List.getElem?_append_left (by rwa [resetPowerCode_length])]
  have gg (j : ℕ) (hj : j<147) : code[(entry+43)+j]?=(modularPowerCode (entry+43))[j]? := by
    rw [Nat.add_assoc,fetch (43+j) (by omega)]
    have a : (exponentCode entry++resetPowerCode (entry+12)).length=43:=by simp [resetPowerCode_length];rfl
    rw [oddPowerCode,List.append_assoc (exponentCode entry++_),List.getElem?_append_right (by omega),a,Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by exact hj)
  have zz : code[entry+190]?=some (.fieldSub 18 18 22) := by
    have len : (exponentCode entry++resetPowerCode (entry+12)++modularPowerCode (entry+43)).length=190:=by
      simp [resetPowerCode_length];rfl
    rw [fetch 190 (by decide),oddPowerCode,List.getElem?_append_right (by omega),len];rfl
  obtain ⟨p1,l1,n62,n63,n64,n65,ns1,fs1,c1,sp1⟩:=exponent_run code entry (run code input t) d q k ee pc live ports.width rq rk
  simp only [at_succ] at p1 l1 n62 n63 n64 n65 ns1 fs1 c1 sp1
  have reset:=resetPower_correct code input t1 (entry+12) d E f a hd (exponent_pos q3 hk) ff p1 l1 n62 n63 n64 n65
    (fun i hi ↦ (congrFun fs1 _).trans (mem.modulus i hi)) (fun i hi ↦ (congrFun fs1 _).trans (mem.sample i hi))
  obtain ⟨p3,l3,r3,b3,c3,sp3,ns3,fs3⟩:=
    modularPower_framed_correct code input t2 (entry+43) d E f a gg hd hm deg small reset.pc reset.live reset.regs reset.banks
  obtain ⟨pp,go,nt,modulus,vv,fs,cc,ss⟩:=subtract_one code z (entry+190) d f a q k zz p3 l3 r3 b3 hd
  have ntHigh (j : ℕ) (hj : 71≤j) : (step code z).naturals j=(run code input t).naturals j:=
    (nt j).trans ((ns3 j (by omega)).trans ((reset.highRegs j (by omega) (by omega) (by omega) (by omega)).trans (ns1 j hj)))
  have high (j : ℕ) (hj : 9*d+3≤j) : (step code z).fields j=(run code input t).fields j :=
    (fs j hj).trans ((fs3 j hj).trans ((reset.highFields j (by omega)).trans (congrFun fs1 j)))
  have cost1 : z.fieldOps=(run code input t).fieldOps+E.size*(8*d*d):=c3.trans (by rw [reset.ops,c1])
  have cap1 : z.fieldSpace≤max (run code input t).fieldSpace (9*d+3):=by
    have m:=reset.space
    rw [sp1] at m
    exact sp3.trans (max_le (m.trans (max_le_max_left _ (by omega))) (le_max_right ..))
  let n:=4*k+9+resetPowerFuel d E+E.size*powerRoundFuel d+2+1
  have clock : t+n=t3+1:=by dsimp [n,t1,t2,t3];omega
  refine ⟨n,?_⟩
  rw [clock,show run code input (t3+1)=step code z from by rw [run]]
  exact ⟨pp,go,ports.congr (fun j hj ↦ ntHigh j (by simp at hj;omega)),modulus,vv,
    fun j hj ↦ ntHigh j (by omega),high,cc.trans (by rw [cost1]),ss.trans (max_le cap1 (le_max_right ..))⟩
end ANTLocal.Ch20.CantorZassenhaus
