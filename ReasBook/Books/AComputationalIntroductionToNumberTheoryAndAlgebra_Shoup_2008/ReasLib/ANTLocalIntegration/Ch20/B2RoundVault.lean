/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.RoundVault
open ANTLocal.Computation EDFMachine B2Machine
open Polynomial

def base (w : ℕ) := 65536*w
def doubling : NatCommand := .add 3 3 3
def save : List NatCommand :=
  [.store 3 0,.constant 0 1,.add 3 3 0,.store 3 1,.add 3 3 0,.store 3 2,
   .add 1 1 2,.constant 2 4,.add 1 1 2,.add 3 3 0,.add 3 3 0,.store 3 4,.add 3 3 0,.constant 2 5]
def beginCode := controlCode (List.replicate 16 doubling ++ save)
def body : List NatCommand := [.load 4 2,.store 3 4,.add 2 2 0,.add 3 3 0]
def loopCode (e : ℕ) : Program :=
  [det (.branchNatLt 2 1 (e+1) (e+6))] ++ controlCode body ++ [det (.jump e)]

private theorem doubles {F : Type*} (s : State F) (n : ℕ) :
    let z := controlState (List.replicate n doubling) s
    z.naturals 3=2^n*s.naturals 3 ∧ ∀ j, j≠3 → z.naturals j=s.naturals j := by
  induction n generalizing s with
  | zero => simp [controlState]
  | succ n ih =>
    let a := doubling.apply s
    obtain ⟨h,k⟩ := ih a
    simp only [List.replicate_succ,controlState,List.foldl_cons]
    refine ⟨?_,?_⟩
    · change (controlState (List.replicate n doubling) a).naturals 3=_
      rw [h,pow_succ]
      simp [a,doubling,NatCommand.apply,NatCommand.effect]
      ring
    · intro j hj
      exact (k j hj).trans (by simp [a,doubling,NatCommand.apply,NatCommand.effect,hj])

structure At {F : Type*} (s start : State F) (e w q r h i : ℕ) : Prop where
  pc : s.pc=e
  live : s.status=.running
  one : s.naturals 0=1
  stop : s.naturals 1=4+r+h
  index : s.naturals 2=i
  dest : s.naturals 3=base w+i
  card : s.naturals (base w)=q
  rank : s.naturals (base w+1)=r
  count : s.naturals (base w+2)=h
  saved : ∀ j, 4 ≤ j → j < i → s.naturals (base w+j)=start.naturals j
  unread : ∀ j, i ≤ j → j < 4+r+h → s.naturals j=start.naturals j

private theorem saved_values {F : Type*} (a : State F) (B q r h : ℕ)
    (at3 : a.naturals 3=B) (a0 : a.naturals 0=q) (a1 : a.naturals 1=r)
    (a2 : a.naturals 2=h) (big : 5+r+h<B) :
    let z:=controlState save a
    z.naturals 0=1 ∧ z.naturals 1=4+r+h ∧ z.naturals 2=5 ∧ z.naturals 3=B+5 ∧
      z.naturals B=q ∧ z.naturals (B+1)=r ∧ z.naturals (B+2)=h ∧
      z.naturals (B+4)=a.naturals 4 ∧
      ∀ j, 5≤j → j<4+r+h → z.naturals j=a.naturals j := by
  let s1 : State F := ( .store 3 0 : NatCommand).apply a
  let n1 := Function.update a.naturals (B) (q)
  have t1 : s1.naturals=n1 := by
    change ( .store 3 0 : NatCommand).effect a.naturals=_
    simp (disch:=omega) [NatCommand.effect,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s2 : State F := ( .constant 0 1 : NatCommand).apply s1
  let n2 := Function.update n1 (0) (1)
  have t2 : s2.naturals=n2 := by
    change ( .constant 0 1 : NatCommand).effect s1.naturals=_
    rw [t1]
    simp (disch:=omega) [NatCommand.effect,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s3 : State F := ( .add 3 3 0 : NatCommand).apply s2
  let n3 := Function.update n2 (3) (B+1)
  have t3 : s3.naturals=n3 := by
    change ( .add 3 3 0 : NatCommand).effect s2.naturals=_
    rw [t2]
    simp (disch:=omega) [NatCommand.effect,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s4 : State F := ( .store 3 1 : NatCommand).apply s3
  let n4 := Function.update n3 (B+1) (r)
  have t4 : s4.naturals=n4 := by
    change ( .store 3 1 : NatCommand).effect s3.naturals=_
    rw [t3]
    simp (disch:=omega) [NatCommand.effect,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s5 : State F := ( .add 3 3 0 : NatCommand).apply s4
  let n5 := Function.update n4 (3) (B+2)
  have t5 : s5.naturals=n5 := by
    change ( .add 3 3 0 : NatCommand).effect s4.naturals=_
    rw [t4]
    simp (disch:=omega) [NatCommand.effect,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s6 : State F := ( .store 3 2 : NatCommand).apply s5
  let n6 := Function.update n5 (B+2) (h)
  have t6 : s6.naturals=n6 := by
    change ( .store 3 2 : NatCommand).effect s5.naturals=_
    rw [t5]
    simp (disch:=omega) [NatCommand.effect,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s7 : State F := ( .add 1 1 2 : NatCommand).apply s6
  let n7 := Function.update n6 (1) (r+h)
  have t7 : s7.naturals=n7 := by
    change ( .add 1 1 2 : NatCommand).effect s6.naturals=_
    rw [t6]
    simp (disch:=omega) [NatCommand.effect,n7,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s8 : State F := ( .constant 2 4 : NatCommand).apply s7
  let n8 := Function.update n7 (2) (4)
  have t8 : s8.naturals=n8 := by
    change ( .constant 2 4 : NatCommand).effect s7.naturals=_
    rw [t7]
    simp (disch:=omega) [NatCommand.effect,n8,n7,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s9 : State F := ( .add 1 1 2 : NatCommand).apply s8
  let n9 := Function.update n8 (1) (r+h+4)
  have t9 : s9.naturals=n9 := by
    change ( .add 1 1 2 : NatCommand).effect s8.naturals=_
    rw [t8]
    simp (disch:=omega) [NatCommand.effect,n9,n8,n7,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s10 : State F := ( .add 3 3 0 : NatCommand).apply s9
  let n10 := Function.update n9 (3) (B+3)
  have t10 : s10.naturals=n10 := by
    change ( .add 3 3 0 : NatCommand).effect s9.naturals=_
    rw [t9]
    simp (disch:=omega) [NatCommand.effect,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s11 : State F := ( .add 3 3 0 : NatCommand).apply s10
  let n11 := Function.update n10 (3) (B+4)
  have t11 : s11.naturals=n11 := by
    change ( .add 3 3 0 : NatCommand).effect s10.naturals=_
    rw [t10]
    simp (disch:=omega) [NatCommand.effect,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s12 : State F := ( .store 3 4 : NatCommand).apply s11
  let n12 := Function.update n11 (B+4) (a.naturals 4)
  have t12 : s12.naturals=n12 := by
    change ( .store 3 4 : NatCommand).effect s11.naturals=_
    rw [t11]
    simp (disch:=omega) [NatCommand.effect,n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s13 : State F := ( .add 3 3 0 : NatCommand).apply s12
  let n13 := Function.update n12 (3) (B+5)
  have t13 : s13.naturals=n13 := by
    change ( .add 3 3 0 : NatCommand).effect s12.naturals=_
    rw [t12]
    simp (disch:=omega) [NatCommand.effect,n13,n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  let s14 : State F := ( .constant 2 5 : NatCommand).apply s13
  let n14 := Function.update n13 (2) (5)
  have t14 : s14.naturals=n14 := by
    change ( .constant 2 5 : NatCommand).effect s13.naturals=_
    rw [t13]
    simp (disch:=omega) [NatCommand.effect,n14,n13,n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,at3,a0,a1,a2,Function.update_of_ne,Nat.add_assoc]
  change s14.naturals 0=_ ∧ _
  change s14.naturals 0=_ ∧ s14.naturals 1=_ ∧ s14.naturals 2=_ ∧ s14.naturals 3=_ ∧ s14.naturals B=_ ∧ s14.naturals (B+1)=_ ∧ s14.naturals (B+2)=_ ∧ s14.naturals (B+4)=_ ∧ ∀ j, 5≤j → j<4+r+h → s14.naturals j=a.naturals j
  rw [t14]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try intro j lo hi
  all_goals simp (disch:=omega) [n14,n13,n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,Function.update_of_ne,Nat.add_assoc] <;> omega

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3000 in
theorem boot {F : Type*} [Field F] (P : Program) (s : State F) (w q r h : ℕ)
    (site : Placed P 0 beginCode) (pc : s.pc=0) (live : s.status=.running)
    (hw : s.naturals 3=w) (hq : s.naturals 0=q) (hr : s.naturals 1=r) (hh : s.naturals 2=h)
    (big : 5+r+h < base w) :
    ∃ z, DetPath P s z 30 ∧ At z s 30 w q r h 5 ∧ z.fields=s.fields ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps := by
  let a := controlState (List.replicate 16 doubling) s
  let z := controlState save a
  have eq : controlState (List.replicate 16 doubling ++ save) s=z := by
    simp only [z,a,controlState,List.foldl_append]
  have path := control_run P 0 _ s site pc live
  rw [eq] at path
  have time : (List.replicate 16 doubling ++ save).length=30 := rfl
  have all := controlledState_frame (List.replicate 16 doubling ++ save) s
  rw [eq,time,pc] at all
  obtain ⟨atPC,status,fields,ops,room⟩ := all
  have ⟨at3,away⟩ := doubles s 16
  change a.naturals 3=_ at at3
  rw [hw] at at3
  change a.naturals 3=base w at at3
  have a0 : a.naturals 0=q := (away _ (by decide)).trans hq
  have a1 : a.naturals 1=r := (away _ (by decide)).trans hr
  have a2 : a.naturals 2=h := (away _ (by decide)).trans hh
  have a4 : a.naturals 4=s.naturals 4 := away _ (by decide)
  obtain ⟨one,endAt,i,dest,c,rank,count,index4,other⟩ := saved_values a (base w) q r h at3 a0 a1 a2 big
  refine ⟨z,path,⟨atPC,status.trans live,one,endAt,i,dest,c,rank,count,?_,?_⟩,fields,room,ops⟩
  · intro j lo hi
    have same : j=4 := by omega
    subst j
    exact index4.trans a4
  · intro j lo hi
    exact (other j lo hi).trans (away j (by omega))

private theorem advance {F : Type*} [Field F] (P : Program) (s st : State F)
    (e w q r h i : ℕ) (site : Placed P e (loopCode e))
    (a : At s st e w q r h i) (lo : 5 ≤ i) (active : i<4+r+h) (big : 5+r+h < base w) :
    ∃ z, DetPath P s z 6 ∧ At z st e w q r h (i+1) ∧ z.fields=s.fields ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps := by
  obtain ⟨head,tail⟩ := placed_append (show Placed P e ([det (.branchNatLt 2 1 (e+1) (e+6))] ++ (controlCode body ++ [det (.jump e)])) by simpa only [loopCode,List.append_assoc] using site)
  obtain ⟨cmd,back⟩ := placed_append tail
  let m := {s with pc:=e+1}
  let n := controlState body m
  let z := {n with pc:=e}
  have f : P[e]?=some (det (.branchNatLt 2 1 (e+1) (e+6))) := by
    simpa using head 0 (by simp)
  have take : DetPath P s m 1 := by
    simpa only [a.index,a.stop,if_pos active,m] using lt_branch_run P s f a.pc a.live
  have nd : DetPath P m n 4 := control_run P (e+1) body m cmd rfl a.live
  have frame := controlledState_frame body m
  have pc : n.pc=e+5 := by exact frame.1
  have live : n.status=.running := a.live
  have b : Placed P (e+5) [det (.jump e)] := back
  have again : DetPath P n z 1 := jump_run P n (by simpa using b 0 (by simp)) pc live
  have cell : s.naturals i=st.naturals i := a.unread i le_rfl active
  have nat (j : ℕ) (h2 : j≠2) (h3 : j≠3) (h4 : j≠4) (hv : j≠base w+i) :
      z.naturals j=s.naturals j := by
    simp (disch:=omega) [z,n,m,controlState,body,NatCommand.apply,NatCommand.effect,
      a.dest,Function.update_of_ne,h2,h3,h4,hv]
  refine ⟨z,(take.trans nd).trans again,⟨rfl,live, (nat _ (by decide) (by decide) (by decide) (by omega)).trans a.one,
    (nat _ (by decide) (by decide) (by decide) (by omega)).trans a.stop,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · simp (disch:=omega) [z,n,m,controlState,body,NatCommand.apply,NatCommand.effect,a.index,a.dest,a.one,Function.update_of_ne]
  · simp (disch:=omega) [z,n,m,controlState,body,NatCommand.apply,NatCommand.effect,a.index,a.dest,a.one,Function.update_of_ne,Nat.add_assoc]
  · exact (nat _ (by omega) (by omega) (by omega) (by omega)).trans a.card
  · exact (nat _ (by omega) (by omega) (by omega) (by omega)).trans a.rank
  · exact (nat _ (by omega) (by omega) (by omega) (by omega)).trans a.count
  · intro j min max
    by_cases eq : j=i
    · subst j
      simp (disch:=omega) [z,n,m,controlState,body,NatCommand.apply,NatCommand.effect,a.index,a.dest,Function.update_of_ne,cell]
    · exact (nat _ (by omega) (by omega) (by omega) (by omega)).trans (a.saved _ min (by omega))
  · intro j min max
    exact (nat _ (by omega) (by omega) (by omega) (by omega)).trans (a.unread _ (by omega) max)

theorem copy {F : Type*} [Field F] (P : Program) (s st : State F)
    (e w q r h i k : ℕ) (site : Placed P e (loopCode e))
    (a : At s st e w q r h i) (lo : 5 ≤ i) (length : i+k=4+r+h) (big : 5+r+h < base w) :
    ∃ z t, DetPath P s z t ∧ At z st (e+6) w q r h (4+r+h) ∧ z.fields=s.fields ∧
      z.fieldSpace=s.fieldSpace ∧ z.fieldOps=s.fieldOps := by
  induction k generalizing s i with
  | zero =>
    simp only [Nat.add_zero] at length
    subst i
    let z := {s with pc:=e+6}
    have f : P[e]?=some (det (.branchNatLt 2 1 (e+1) (e+6))) := by
      have h : P[e+0]?=some (det (.branchNatLt 2 1 (e+1) (e+6))) := site 0 (by change 0<6;decide)
      simpa only [Nat.add_zero] using h
    have run : DetPath P s z 1 := by
      simpa only [a.index,a.stop,lt_self_iff_false,if_false,z] using lt_branch_run P s f a.pc a.live
    exact ⟨z,1,run,⟨rfl,a.live,a.one,a.stop,a.index,a.dest,a.card,a.rank,a.count,a.saved,a.unread⟩,rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨m,path,next,mf,ms,mo⟩ := advance P s st e w q r h i site a lo (by omega) big
    obtain ⟨z,t,tail,last,zf,zs,zo⟩ := ih m (i+1) next (by omega) (by omega)
    exact ⟨z,6+t,path.trans tail,last,zf.trans mf,zs.trans ms,zo.trans mo⟩

end ANTLocal.Ch20.Berlekamp.RoundVault
end
