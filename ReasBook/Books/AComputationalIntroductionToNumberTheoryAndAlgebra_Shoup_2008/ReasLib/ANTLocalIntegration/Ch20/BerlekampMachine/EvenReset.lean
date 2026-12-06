/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.OddPrefix
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Shadow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff.Reset
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.B2Machine
open FieldRAM (nextField)

def setup : List NatCommand := [.constant 0 0,.constant 2 1,.constant 8 0,.add 4 5 0,.add 6 19 0]
def ptrs : List NatCommand := [.add 10 8 8,.add 12 10 10,.add 12 12 2]
def sweep (e : ℕ) : Program := [det (.branchNatLt 8 6 (e+1) (e+10))] ++
  (controlCode ptrs ++ deterministic [.branchNatLt 8 4 (e+5) (e+7),.fieldMove 10 12,.jump (e+8),
    .fieldConst 10 0,.natAdd 8 8 2,.jump e])
def finish : List NatCommand := [.constant 0 0,.add 2 5 0,.add 0 15 0,.constant 4 0,
  .constant 6 0,.constant 8 0,.constant 10 0,.constant 12 0,.constant 14 0,.constant 16 0]
def code (e go : ℕ) : Program :=
  controlCode setup ++ (sweep (e+5) ++ (controlCode finish ++ [det (.jump go)]))

private structure Cursor {F : Type*} [Field F] (e w d j : ℕ) (s t : State F) : Prop where
  pc : t.pc=e
  live : t.status=.running
  count : t.naturals 8=j
  stop : t.naturals 6=w
  limit : t.naturals 4=d
  one : t.naturals 2=1
  nat : ∀ i, t.naturals (2*i+1)=s.naturals (2*i+1)
  high : ∀ i, 16 < 2*i → t.naturals (2*i)=s.naturals (2*i)
  odd : ∀ i, t.fields (2*i+1)=s.fields (2*i+1)
  copied : ∀ i, i<j → t.fields (2*i)=if i<d then s.fields (4*i+1) else 0
  highField : ∀ i, j ≤ i → t.fields (2*i)=s.fields (2*i)
  cost : t.fieldOps=s.fieldOps
  space : t.fieldSpace≤max s.fieldSpace (4*w)

private theorem one_cycle {F : Type*} [Field F] (P : Program) (e w d j : ℕ) (s t : State F)
    (loc : Placed P e (sweep e)) (st : Cursor e w d j s t) (hw : j<w) :
    ∃ n z, DetPath P t z n ∧ Cursor e w d (j+1) s z := by
  let a := {t with pc:=e+1}
  have first : P[e]?=some (det (.branchNatLt 8 6 (e+1) (e+10))) := by
    simpa [sweep] using loc 0 (by change 0<10;decide)
  have enter := lt_branch_run P t first st.pc st.live
  rw [if_pos (by rw [st.count,st.stop];exact hw)] at enter
  let b := controlState ptrs a
  have range : Placed P (e+1) (controlCode ptrs) := (placed_append (placed_append loc).2).1
  have pp : DetPath P a b 3 := control_run P (e+1) ptrs _ range rfl st.live
  have pcB : b.pc=e+4 := by simp [b,a,ptrs,controlState,NatCommand.apply]
  have read1 : b.naturals 10=2*j := by simp [b,a,ptrs,controlState,NatCommand.apply,NatCommand.effect,st.count];omega
  have read2 : b.naturals 12=4*j+1 := by simp [b,a,ptrs,controlState,NatCommand.apply,NatCommand.effect,st.count,st.one];omega
  have frame (i : ℕ) (h10 : i≠10) (h12 : i≠12) : b.naturals i=t.naturals i := by
    simp [b,a,ptrs,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,h10,h12]
  have b8 : b.naturals 8=j := (frame _ (by decide) (by decide)).trans st.count
  have b4 : b.naturals 4=d := (frame _ (by decide) (by decide)).trans st.limit
  have b2 : b.naturals 2=1 := (frame _ (by decide) (by decide)).trans st.one
  have branch : P[e+4]?=some (det (.branchNatLt 8 4 (e+5) (e+7))) := loc 4 (by change 4<10;decide)
  have select := lt_branch_run P b branch pcB st.live
  let v := if j<d then s.fields (4*j+1) else 0
  obtain ⟨k,c,part,ct,cv,cn,cf,co,csp⟩ :
      ∃ (k : ℕ) (c : State F), DetPath P b c k ∧ c.pc=e+8 ∧ c.status=.running ∧ c.naturals=b.naturals ∧
      c.fields=Function.update t.fields (2*j) v ∧ c.fieldOps=t.fieldOps ∧
      c.fieldSpace≤max t.fieldSpace (4*w) := by
    by_cases h : j<d
    · rw [if_pos (by rwa [b8,b4])] at select
      let b' := {b with pc:=e+5}
      let c' := nextField b' (2*j) (s.fields (4*j+1)) [4*j+1] 0
      have read : P[e+5]?=some (det (.fieldMove 10 12)) := loc 5 (by change 5<10;decide)
      have odd := st.odd (2*j)
      rw [show 2*(2*j)+1=4*j+1 by omega] at odd
      have doMove : DetPath P b' c' 1 := DetPath.one read (by
        simp [FieldRAM.step,b',det_fetch read,show b.status=.running from st.live,read1,read2,c',show b.fields=t.fields from rfl,odd])
      have endJump : P[e+6]?=some (det (.jump (e+8))) := loc 6 (by change 6<10;decide)
      have back := jump_run P c' endJump (by rfl) st.live
      refine ⟨_,_,select.trans (doMove.trans back),rfl,st.live,rfl,?_,rfl,?_⟩
      · simp only [v, h, if_pos, if_neg]; rfl
      · change max (max t.fieldSpace (2*j+1)) (4*j+1+1) ≤ _
        omega
    · rw [if_neg (by rwa [b8,b4])] at select
      let b' := {b with pc:=e+7}
      let c' := nextField b' (2*j) (0:F) [] 0
      have pick : P[e+7]?=some (det (.fieldConst 10 0)) := loc 7 (by change 7<10;decide)
      have zero : DetPath P b' c' 1 := DetPath.one pick (by
        simp [FieldRAM.step,b',det_fetch pick,show b.status=.running from st.live,read1,c'])
      refine ⟨_,c',select.trans zero,rfl,st.live,rfl,?_,rfl,?_⟩
      · simp only [v, h, if_pos, if_neg]; rfl
      · change max t.fieldSpace (2*j+1) ≤ _;omega
  have add : P[c.pc]?=some (det (.natAdd 8 8 2)) := by rw [ct];exact loc 8 (by change 8<10;decide)
  let out := FieldRAM.nextNat c 8 (j+1)
  have adv : DetPath P c out 1 := DetPath.one add (by simp [FieldRAM.step,cv,det_fetch add,cn,b8,b2,out])
  have last : P[e+9]?=some (det (.jump e)) := loc 9 (by change 9<10;decide)
  have pcO : out.pc=e+9 := by change c.pc+1=_;omega
  have back := jump_run P out last pcO cv
  have nf (i : ℕ) (h8 : i≠8) (h10 : i≠10) (h12 : i≠12) : out.naturals i=t.naturals i := by
    simp only [out,FieldRAM.nextNat,cn,Function.update_of_ne h8,frame i h10 h12]
  refine ⟨_,_,enter.trans (pp.trans (part.trans (adv.trans back))),rfl,cv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [out,FieldRAM.nextNat]
  · exact (nf _ (by decide) (by decide) (by decide)).trans st.stop
  · exact (nf _ (by decide) (by decide) (by decide)).trans st.limit
  · exact (nf _ (by decide) (by decide) (by decide)).trans st.one
  · intro i;exact (nf _ (by omega) (by omega) (by omega)).trans (st.nat i)
  · intro i hi;exact (nf _ (by omega) (by omega) (by omega)).trans (st.high i hi)
  · intro i
    change c.fields (2*i+1)=_
    rw [cf,Function.update_of_ne (by omega),st.odd]
  · intro i hi
    change c.fields (2*i)=_
    rw [cf]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · rw [Function.update_of_ne (by omega),st.copied _ lt]
    · rw [Function.update_self]
  · intro i hi
    change c.fields (2*i)=_
    rw [cf,Function.update_of_ne (by omega),st.highField _ (by omega)]
  · exact co.trans st.cost
  · have := st.space
    exact csp.trans (max_le this (le_max_right _ _))

private theorem loop {F : Type*} [Field F] (P : Program) (e w d : ℕ) (s : State F)
    (loc : Placed P e (sweep e)) (n j : ℕ) (count : n+j=w) (t : State F) (st : Cursor e w d j s t) :
    ∃ ticks z, DetPath P t z ticks ∧ Cursor (e+10) w d w s z := by
  induction n generalizing j t with
  | zero =>
    have eq : j=w := by omega
    subst j
    have first : P[e]?=some (det (.branchNatLt 8 6 (e+1) (e+10))) := by
      simpa [sweep] using loc 0 (by change 0<10;decide)
    have leave := lt_branch_run P t first st.pc st.live
    rw [if_neg (by rw [st.count,st.stop];omega)] at leave
    exact ⟨1,_,leave,⟨rfl,st.live,st.count,st.stop,st.limit,st.one,st.nat,st.high,st.odd,
      st.copied,st.highField,st.cost,st.space⟩⟩
  | succ n ih =>
    obtain ⟨k,a,step,mid⟩ := one_cycle P e w d j s t loc st (by omega)
    obtain ⟨j,z,rest,done⟩ := ih (j+1) (by omega) a mid
    exact ⟨_,z,step.trans rest,done⟩

/-- Wipe the complete live portion of the even bank, copy the radical there,
and initialize the even natural bank to the ordinary dense public input.
All odd archive cells survive, including every SFD header and coefficient. -/
theorem prepare {F : Type*} [Field F] [Fintype F] (P : Program) (e go resume C : ℕ)
    (f : F[X]) (bs : List (F[X]×ℕ)) (s : State F) (loc : Placed P e (code e go))
    (arch : OddArchive f bs s e C) (widthLe : (squarefreeProduct bs).natDegree≤f.natDegree) :
    let I := polynomialInput [Fintype.card F] [squarefreeProduct bs]
    ∃ n z, DetPath P s z n ∧
      Banked go resume (max s.fieldSpace (4*(f.natDegree+1)))
        (fun i => s.naturals (oddCell i)) (fun i => s.fields (oddCell i))
        (withPriorCharge s.fieldOps (FieldRAM.initial I)) z := by
  let w := f.natDegree+1
  let d := (squarefreeProduct bs).natDegree+1
  let q := Fintype.card F
  let I := polynomialInput [q] [squarefreeProduct bs]
  obtain ⟨first,body⟩ := placed_append loc
  obtain ⟨head,tail⟩ := placed_append body
  obtain ⟨last,branch⟩ := placed_append tail
  let a := controlState setup s
  have introPath : DetPath P s a 5 := control_run P e setup s first arch.pc arch.live
  have h : Cursor (e+5) w d 0 s a := by
    constructor
    · simp [a,controlState,setup,NatCommand.apply,arch.pc]
    · exact arch.live
    · simp [a,controlState,setup,NatCommand.apply,NatCommand.effect]
    · simp [a,controlState,setup,NatCommand.apply,NatCommand.effect,arch.original,w]
    · simp [a,controlState,setup,NatCommand.apply,NatCommand.effect,arch.width,d]
    · simp [a,controlState,setup,NatCommand.apply,NatCommand.effect]
    · intro i;simp (disch := omega) [a,controlState,setup,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
    · intro i hi;simp (disch := omega) [a,controlState,setup,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
    · intro _;rfl
    · omega
    · intro _ _; rfl
    · rfl
    · exact le_max_left _ _
  obtain ⟨m,b,loopPath,out⟩ := loop P (e+5) w d s head w 0 (by omega) a h
  let c := controlState finish b
  have pcB : b.pc=e+15 := by rw [out.pc]
  have finishPath : DetPath P b c 10 := control_run P (e+15) finish b last pcB out.live
  have pcC : c.pc=e+25 := by simp [c,controlState,finish,NatCommand.apply,pcB]
  have endJump : P[e+25]?=some (det (.jump go)) := branch 0 (by simp)
  have onward := jump_run P c endJump pcC out.live
  have bq : b.naturals 15=q := (out.nat 7).trans arch.card
  have bd : b.naturals 5=d := (out.nat 2).trans arch.width
  have naturals (i : ℕ) : c.naturals (evenCell i)=(FieldRAM.initial I).naturals i := by
    have nz (j : ℕ) (hj : 2 ≤ j) : (FieldRAM.initial I).naturals j=0 := by
      change ([q,d][j]?).getD 0=0
      rw [List.getElem?_eq_none (by simpa using hj)];rfl
    match i with
    | 0 => change c.naturals 0=q;simp [c,controlState,finish,NatCommand.apply,NatCommand.effect,bq]
    | 1 => change c.naturals 2=d;simp [c,controlState,finish,NatCommand.apply,NatCommand.effect,bd]
    | i+2 =>
      rw [nz _ (by omega)]
      by_cases hi : i<7
      · interval_cases i <;> rfl
      · have bound : 16 < 2*(i+2) := by omega
        simp (disch := omega) only [c,controlState,finish,List.foldl_cons,List.foldl_nil,NatCommand.apply,
          NatCommand.effect,evenCell,Function.update_of_ne]
        exact (out.high _ bound).trans (arch.cleanNat _ bound)
  have field (i : ℕ) : c.fields (evenCell i)=(FieldRAM.initial I).fields i := by
    change b.fields (2*i)=((polynomialCoefficients (squarefreeProduct bs)++[])[i]?).getD 0
    rw [List.append_nil]
    have len : (polynomialCoefficients (squarefreeProduct bs)).length=d := by simp [polynomialCoefficients,d]
    by_cases low : i<d
    · rw [out.copied i (by dsimp [d,w] at *;omega),if_pos low,arch.radical i low,
        List.getElem?_eq_getElem (by omega),Option.getD_some]
      simp only [polynomialCoefficients,List.getElem_ofFn]
    · rw [List.getElem?_eq_none (by omega)]
      by_cases left : i<w
      · rw [out.copied i left,if_neg low];rfl
      · exact (out.highField i (by omega)).trans (arch.cleanField i (by omega))
  refine ⟨_,_,introPath.trans (loopPath.trans (finishPath.trans onward)),rfl,out.live,naturals,field,
    ?_,fun i => out.odd i,?_,out.space.trans (le_max_left _ _)⟩
  · intro i _
    change c.naturals (2*i+1)=s.naturals (2*i+1)
    simp (disch := omega) only [c,controlState,finish,List.foldl_cons,List.foldl_nil,NatCommand.apply,
      NatCommand.effect,Function.update_of_ne]
    exact out.nat i
  · change b.fieldOps=0+s.fieldOps
    simpa using out.cost
end ANTLocal.Ch20.Berlekamp.Handoff.Reset
end
