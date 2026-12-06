/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine Polynomial

def MulAt {F : Type*} (code : Program) (s : State F) (x y : F) : Prop :=
  s.status=.running ∧ code[s.pc]?=some (.fieldMul 5 1 2) ∧
    s.fields (s.naturals 1)=x ∧ s.fields (s.naturals 2)=y

private structure InnerAt {F : Type*} (s : State F) (entry n a b c t j : ℕ) : Prop where
  pc : s.pc=entry+4
  live : s.status=.running
  width : s.naturals 0=n
  left : s.naturals 1=a
  right : s.naturals 2=b
  out : s.naturals 3=c
  tmp : s.naturals 5=t
  ix : s.naturals 6=j
  one : s.naturals 7=1

attribute [local irreducible] run

private theorem inner_step {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry n a b c t j : ℕ) (start : InnerAt (run code input time) entry n a b c t j)
    (fetch : ∀ u<11, code[entry+u]?=(schoolbookRowCode entry)[u]?) (active : j<n) (ct : c≠t) :
    let s:=run code input time
    let z:=run code input (time+7)
    InnerAt z entry n a (b+1) (c+1) t (j+1) ∧
      ∀ k, k≠t → k≠c → z.fields k=s.fields k := by
  have f4 : code[entry+4]?=some (.branchNatLt 6 0 (entry+5) (entry+11)) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.fieldMul 5 1 2) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.fieldAdd 3 3 5) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.natAdd 2 2 7) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.natAdd 3 3 7) := fetch 8 (by decide)
  have f9 : code[entry+9]?=some (.natAdd 6 6 7) := fetch 9 (by decide)
  have f10 : code[entry+10]?=some (.jump (entry+4)) := fetch 10 (by decide)
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try intro k kt kc
  all_goals simp only [run]
  all_goals simp [step,nextNat,nextField,touch,Function.update_of_ne,
    start.pc,start.live,start.width,start.left,start.right,start.out,start.tmp,start.ix,start.one,
    active,f4,f5,f6,f7,f8,f9,f10,Nat.add_assoc] <;> simp_all

private theorem observe_row {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry n A B C T i : ℕ) (j : Fin n)
    (fetch : ∀ k<11, code[entry+k]?=(schoolbookRowCode entry)[k]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (ports : let m:=(run code input time).naturals
      m 0=n ∧ m 1=A ∧ m 2=B ∧ m 3=C ∧ m 4=i ∧ m 5=T)
    (aLow : A+i<C+i) (bLow : B+n≤C+i) (temp : C+i+n≤T) :
    MulAt code (run code input (time+5+7*j.val))
      ((run code input time).fields (A+i)) ((run code input time).fields (B+j.val)) := by
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := ports
  have f0 : code[entry]?=some (.natAdd 1 1 4) := fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.natAdd 3 3 4) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.natConst 6 0) := fetch 2 (by decide)
  have f3 : code[entry+3]?=some (.natConst 7 1) := fetch 3 (by decide)
  have f4 : code[entry+4]?=some (.branchNatLt 6 0 (entry+5) (entry+11)) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.fieldMul 5 1 2) := fetch 5 (by decide)
  let s:=run code input time
  have initial : InnerAt (run code input (time+4)) entry n (A+i) B (C+i) T 0 ∧
      (run code input (time+4)).fields=s.fields := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> simp only [run] <;>
      simp [s,step,nextNat,pc,live,r0,r1,r2,r3,r4,r5,f0,f1,f2,f3,Nat.add_assoc]
  have walk (k : ℕ) (hk : k≤j.val) :
      let z:=run code input (time+4+7*k)
      InnerAt z entry n (A+i) (B+k) (C+i+k) T k ∧
        z.fields (A+i)=s.fields (A+i) ∧ z.fields (B+j.val)=s.fields (B+j.val) := by
    induction k with
    | zero => simpa using And.intro initial.1 (And.intro (congrFun initial.2 _) (congrFun initial.2 _))
    | succ k ih =>
      obtain ⟨r,l,y⟩ := ih (by omega)
      have lt:=j.isLt
      obtain ⟨next,frm⟩ := inner_step code input (time+4+7*k) entry n (A+i) (B+k) (C+i+k) T k r fetch
        (by omega) (by omega)
      rw [show time+4+7*(k+1)=time+4+7*k+7 by omega]
      exact ⟨next,(frm _ (by omega) (by omega)).trans l,(frm _ (by omega) (by omega)).trans y⟩
  obtain ⟨r,left,right⟩ := walk j le_rfl
  rw [show time+5+7*j.val=time+4+7*j.val+1 by omega,run]
  simp [MulAt,step,r.pc,r.live,r.width,r.ix,j.isLt,f4,f5,r.left,r.right,left,right,s]

private structure OuterAt {F : Type*} (s : State F) (pc n A B C T i : ℕ) : Prop where
  pcVal : s.pc=pc
  live : s.status=.running
  height : s.naturals 8=n
  width : s.naturals 0=n
  row : s.naturals 4=i
  lhs : s.naturals 9=A
  rhs : s.naturals 10=B
  out : s.naturals 11=C
  tmp : s.naturals 5=T

private theorem outer_entry {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t pc n A B C T k : ℕ) (load : ∀ u<18, code[pc+u]?=(schoolbookMulCode pc)[u]?)
    (atRow : OuterAt (run code input t) pc n A B C T k) (active : k<n) :
    let z:=run code input (t+5)
    OuterAt z (pc+5) n A B C T k ∧ z.naturals 1=A ∧ z.naturals 2=B ∧
      z.naturals 3=C ∧ z.fields=(run code input t).fields := by
  have f0 : code[pc]?=some (.branchNatLt 4 8 (pc+1) (pc+18)) := load 0 (by decide)
  have f1 : code[pc+1]?=some (.natConst 6 0) := load 1 (by decide)
  have f2 : code[pc+2]?=some (.natAdd 1 9 6) := load 2 (by decide)
  have f3 : code[pc+3]?=some (.natAdd 2 10 6) := load 3 (by decide)
  have f4 : code[pc+4]?=some (.natAdd 3 11 6) := load 4 (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> simp only [run] <;>
    simp [step,nextNat,atRow.pcVal,atRow.live,atRow.height,atRow.width,atRow.row,atRow.lhs,atRow.rhs,
      atRow.out,atRow.tmp,active,f0,f1,f2,f3,f4,Nat.add_assoc]

theorem convolution_cell {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time pc n A B C T : ℕ)
    (load : ∀ u<18, code[pc+u]?=(schoolbookMulCode pc)[u]?)
    (hp : (run code input time).pc=pc) (running : (run code input time).status=.running)
    (regs : let m:=(run code input time).naturals
      m 8=n ∧ m 0=n ∧ m 4=0 ∧ m 9=A ∧ m 10=B ∧ m 11=C ∧ m 5=T)
    (ha : A+n≤C) (hb : B+n≤C) (ht : C+n+n≤T)
    (i j : Fin n) :
    MulAt code (run code input (time+i.val*(12+7*n)+10+7*j.val))
      ((run code input time).fields (A+i.val)) ((run code input time).fields (B+j.val)) := by
  obtain ⟨r8,r0,r4,r9,r10,r11,r5⟩ := regs
  let src:=run code input time
  have init : OuterAt src pc n A B C T 0 := ⟨hp,running,r8,r0,r4,r9,r10,r11,r5⟩
  have rowFetch (k : ℕ) (hk : k<11) :
      code[(pc+5)+k]?=(schoolbookRowCode (pc+5))[k]? := by
    rw [Nat.add_assoc,load (5+k) (by omega)]
    unfold schoolbookMulCode
    simp only [List.cons_append, show 5+k=Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ k)))) by omega,
      List.getElem?_cons_succ]
    apply List.getElem?_append_left
    simpa [schoolbookRowCode] using hk
  have f16 : code[pc+16]?=some (.natAdd 4 4 7) := load 16 (by decide)
  have f17 : code[pc+17]?=some (.jump pc) := load 17 (by decide)
  have walk (k : ℕ) (hk : k ≤ i.val) :
      let z:=run code input (time+k*(12+7*n))
      OuterAt z pc n A B C T k ∧
        (∀ x, x<C → z.fields x=src.fields x) := by
    induction k with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]; exact ⟨init,fun _ _ => rfl⟩
    | succ k ih =>
      let v:=time+k*(12+7*n)
      let a:=run code input (v+5)
      let u:=v+5+(5+7*n)
      let b:=run code input u
      obtain ⟨atK,fr⟩ := ih (by omega)
      have ki := i.isLt
      obtain ⟨atA,p1,p2,p3,fields⟩ := outer_entry code input v pc n A B C T k load atK (by omega)
      obtain ⟨pb,lb,_,_,_,remain,_,_,_,_,p7,keep⟩ := schoolbookRow_correct code input (v+5)
        (pc+5) n A B C k T a rfl rowFetch atA.pcVal atA.live
        ⟨atA.width,p1,p2,p3,atA.row,atA.tmp⟩ (by omega) (by omega) (by omega) (by omega) (by omega)
      have bPC : b.pc=pc+16 := pb
      have bLive : b.status=.running := lb
      have b7 : b.naturals 7=1 := p7
      have copy (r : ℕ) (ok : r∈([0,4,5,8,9,10,11] : List ℕ)) : b.naturals r=a.naturals r := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
        exact keep r (by omega) (by omega) (by omega) (by omega) (by omega)
      have four : a.naturals 4=k := atA.row
      have endState : run code input (u+2)={nextNat b 4 (k+1) with pc:=pc} := by
        simp only [run]
        change step code (step code b)=_
        simp [step,nextNat,bPC,bLive,f16,f17,b7,copy 4 (by decide),four,Nat.add_assoc]
      rw [show time+(k+1)*(12+7*n)=u+2 by dsimp [u,v]; rw [Nat.add_mul,Nat.one_mul];omega,endState]
      refine ⟨⟨rfl,bLive,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
      · exact (copy 8 (by decide)).trans atA.height
      · exact (copy 0 (by decide)).trans atA.width
      · simp [nextNat]
      · exact (copy 9 (by decide)).trans atA.lhs
      · exact (copy 10 (by decide)).trans atA.rhs
      · exact (copy 11 (by decide)).trans atA.out
      · exact (copy 5 (by decide)).trans atA.tmp
      · intro x hx
        exact (remain x (by omega) (by omega)).trans ((congrFun fields x).trans (fr x hx))
  let t:=time+i.val*(12+7*n)
  obtain ⟨atI,fi⟩ := walk i le_rfl
  obtain ⟨atA,p1,p2,p3,fields⟩ := outer_entry code input t pc n A B C T i.val load atI i.isLt
  have hit := observe_row code input (t+5) (pc+5) n A B C T i.val j rowFetch atA.pcVal atA.live
    ⟨atA.width,p1,p2,p3,atA.row,atA.tmp⟩ (by have := i.isLt;omega) (by omega)
    (by have := i.isLt;omega)
  have left := (congrFun fields (A+i.val)).trans (fi _ (by have := i.isLt;omega))
  have right := (congrFun fields (B+j.val)).trans (fi _ (by have := j.isLt;omega))
  rw [left,right] at hit
  exact hit

theorem convolution_cell_index_injective (n : ℕ) :
    Function.Injective (fun ij : Fin n × Fin n => ij.1.val*(12+7*n)+10+7*ij.2.val) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  dsimp only at eq
  have lt (u v a b : Fin n) (h : u<v) :
      u.val*(12+7*n)+10+7*a.val<v.val*(12+7*n)+10+7*b.val := by
    have m := Nat.mul_le_mul_right (12+7*n) (show u.val+1≤v.val from h)
    rw [Nat.add_mul,Nat.one_mul] at m
    have := a.isLt
    omega
  have same : i=k := by
    rcases lt_trichotomy i k with h|h|h
    · exact False.elim ((lt i k j l h).ne eq)
    · exact h
    · exact False.elim ((lt k i l j h).ne eq.symm)
  subst k
  have sameJ : j=l := Fin.ext (by omega)
  subst l; rfl

end ANTLocal.Ch20.DdfFullSweepLower
