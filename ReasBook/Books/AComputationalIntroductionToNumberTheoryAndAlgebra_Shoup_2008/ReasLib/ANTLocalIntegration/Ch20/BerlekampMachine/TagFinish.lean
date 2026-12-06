/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PaddedTransfer
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TaggedScatter
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.TagFinish
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def packFields : List NatCommand := [.constant 113 0,.constant 115 1,.constant 101 0,.constant 103 0,
  .add 105 73 113,.add 107 73 113,.constant 109 2,.constant 111 1]
def pointers : List NatCommand := [.constant 113 0,.constant 115 1,.add 117 71 71,.add 117 117 83,
  .load 119 83,.add 121 83 115,.add 121 121 115,.load 123 121]
def markers : List NatCommand := [.store 117 113,.add 117 117 115,.store 117 123,
  .add 117 117 115,.store 117 119,.add 117 117 71,.store 117 73]
def start : List NatCommand := [.constant 0 4,.constant 2 1,.constant 1 4,.add 1 1 83]
def code (e : ℕ) : Program := controlCode packFields ++ (PaddedTransfer.code (e+8) ++
  (controlCode pointers ++ (controlCode markers ++ (controlCode start ++
    (TaggedScatter.scan (e+37) ++ (controlCode TaggedScatter.finalize ++ [det .halt]))))))

/-- Convert the protected, strided coefficient and tagged-header arrays into
the book's public output. No oracle, random step or field arithmetic is used. -/
theorem finish {F : Type*} [Field F] (P : Program) (e T : ℕ) (s : State F) (words : List ℕ) (data : List F)
    (loc : Placed P e (code e)) (pc : s.pc=e) (live : s.status=.running)
    (hw : s.naturals 71=words.length) (hs : s.naturals 73=data.length) (ht : s.naturals 83=T)
    (big : words.length+4 ≤ T) (hi : 125 < T) (lo : 2 ≤ words.length)
    (headers : ∀ i,i < words.length → s.naturals (T+2*i)=words[i]?.getD 0)
    (positive : ∀ i,i < words.length → 0 < words[i]?.getD 0)
    (coeff : ∀ i (h : i < data.length), s.fields (2*i)=data[i]) :
    ∃ k z, DetPath P s z k ∧ z.status=.done ∧ (FieldRAM.readOutput z).naturals=words ∧
      (FieldRAM.readOutput z).fields=data ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (2*data.length+1) := by
  obtain ⟨first,rest⟩ := placed_append loc
  obtain ⟨scatter,rest⟩ := placed_append rest
  obtain ⟨pre,rest⟩ := placed_append rest
  obtain ⟨stamp,rest⟩ := placed_append rest
  obtain ⟨enable,endLoc⟩ := placed_append rest
  let n := words.length
  let span := data.length
  let a := controlState packFields s
  have pathA : DetPath P s a 8 := control_run P e packFields s first pc live
  have pa : PaddedTransfer.At (e+8) 0 0 span span 2 1 a := by
    constructor <;> simp [a,controlState,packFields,NatCommand.apply,NatCommand.effect,pc,live,span,hs,
      PaddedTransfer.src,PaddedTransfer.dst,PaddedTransfer.ndata,PaddedTransfer.width,PaddedTransfer.srcStep,
      PaddedTransfer.dstStep,PaddedTransfer.zero,PaddedTransfer.one]
  obtain ⟨k,b,move,atB,keep,ops,room,fields,_⟩ := PaddedTransfer.run P (e+8) 0 0 span span 2 1 a scatter
    pa (by decide) (by intro i j _ _;omega)
  have storedArray (i) (low : i < span) : b.fields i=data[i] := by
    have stored := fields i low
    simpa only [Nat.zero_add,Nat.one_mul,if_pos low] using stored.trans (by simp [low,coeff i low,a,controlState,packFields,NatCommand.apply])
  have bnat (i) (pass : i < 101 ∨ 115 < i) : b.naturals i=s.naturals i := by
    rw [keep i (by unfold PaddedTransfer.src;omega) (by unfold PaddedTransfer.dst;omega)
      (by unfold PaddedTransfer.ndata;omega) (by unfold PaddedTransfer.width;omega)]
    simp (disch := omega) [a,controlState,packFields,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have bn : b.naturals 71=n := (bnat _ (by decide)).trans hw
  have bs : b.naturals 73=span := (bnat _ (by decide)).trans hs
  have bt : b.naturals 83=T := (bnat _ (by decide)).trans ht
  let c := controlState pointers b
  have pathC : DetPath P b c 8 := control_run P (e+18) pointers b pre atB.pc atB.live
  have ch0 : b.naturals T=words[0]?.getD 0 := by
    simpa only [Nat.mul_zero,Nat.add_zero] using (bnat _ (Or.inr (by omega : 115 < T+2*0))).trans (headers 0 (by omega))
  have ch1 : b.naturals (T+2)=words[1]?.getD 0 :=
    (bnat _ (Or.inr (by omega))).trans (headers 1 (by omega))
  have cr : c.naturals 117=T+2*n ∧ c.naturals 119=words[0]?.getD 0 ∧ c.naturals 123=words[1]?.getD 0 ∧
      c.naturals 115=1 ∧ c.naturals 113=0 := by
    simp (disch := omega) [c,pointers,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,bn,bt,ch0,ch1]
    omega
  obtain ⟨ce,c0,c1,increment,zero⟩ := cr
  have cs (i) (ok : i < 100 ∨ 125 < i) : c.naturals i=b.naturals i := by
    simp (disch := omega) [c,pointers,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have cn : c.naturals 71=n := (cs _ (by decide)).trans bn
  have cf : c.naturals 73=span := (cs _ (by decide)).trans bs
  let d := controlState markers c
  have pcC : c.pc=e+26 := by simp [c,pointers,controlState,NatCommand.apply,atB.pc]
  have pathD : DetPath P c d 7 := control_run P (e+26) markers c stamp pcC atB.live
  have fs (i) (np : i≠117) : d.naturals i=
      Function.update (Function.update (Function.update (Function.update c.naturals (T+2*n) 0)
        (T+2*n+1) (words[1]?.getD 0)) (T+2*n+2) (words[0]?.getD 0)) (T+2*n+2+n) span i := by
    simp (disch := omega) [d,markers,controlState,NatCommand.apply,NatCommand.effect,ce,c0,c1,increment,zero,cn,cf,
      Function.update_of_ne,np]
    by_cases h4 : i=T+2*n+2+n
    · subst i;simp
    by_cases h3 : i=T+2*n+2
    · subst i;simp (disch := omega) [Function.update_of_ne]
    by_cases h2 : i=T+2*n+1
    · subst i;simp (disch := omega) [Function.update_of_ne]
    · simp (disch := omega) [Function.update_of_ne]
  let t := controlState start d
  have pcD : d.pc=e+33 := by simp [d,markers,controlState,NatCommand.apply,pcC]
  have pathT : DetPath P d t 4 := control_run P (e+33) start d enable pcD atB.live
  have tn (i) (ge : 3 ≤ i) : t.naturals i=d.naturals i := by
    simp (disch := omega) [t,start,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have dT : d.naturals 83=T := by
    rw [fs _ (by decide)]
    simp (disch := omega) [Function.update_of_ne,cs 83 (by decide),bt]
  have cursor : TaggedScatter.Cursor (e+37) T 2 words t t := by
    refine ⟨?_,atB.live,?_,?_,?_,by omega,fun _ _ => rfl,rfl,rfl,rfl⟩ <;>
      simp [t,start,controlState,NatCommand.apply,NatCommand.effect,pcD,dT] <;> omega
  have payload (i) (l : i < n) : t.naturals (T+2*i)=words[i]?.getD 0 := by
    rw [tn _ (by omega),fs _ (by omega)]
    simp (disch := omega) [Function.update_of_ne,cs _ (Or.inr (by omega : 125 < T+2*i)),bnat _ (Or.inr (by omega : 115 < T+2*i)),headers i l]
  have two : 2 ≤ n := lo
  have zeroAt : t.naturals (T+2*n)=0 := by
    rw [tn _ (by omega),fs _ (by omega)];simp (disch := omega) [Function.update_of_ne]
  have twoAt : t.naturals (T+2*n+1)=words[1]?.getD 0 := by
    rw [tn _ (by omega),fs _ (by omega)];simp (disch := omega) [Function.update_of_ne]
  have oneAt : t.naturals (T+2*n+2)=words[0]?.getD 0 := by
    rw [tn _ (by omega),fs _ (by omega)];simp (disch := omega) [Function.update_of_ne]
  have fieldAt : t.naturals (T+2*n+2+n)=span := by
    rw [tn _ (by omega),fs _ (by omega),Function.update_self]
  obtain ⟨k,z,final,halt,result,length,values,cost,space⟩ :=
    TaggedScatter.scatter_run P (e+37) T span words t endLoc cursor lo big payload positive zeroAt twoAt oneAt fieldAt
  refine ⟨_,z,pathA.trans (move.trans (pathC.trans (pathD.trans (pathT.trans final)))),halt,result,?_,
    cost.trans ops,?_⟩
  · apply List.ext_getElem
    · simpa [FieldRAM.readOutput] using length
    · intro i _ hi
      simp only [FieldRAM.readOutput,List.getElem_ofFn,values]
      exact storedArray i hi
  · change z.fieldSpace ≤ max s.fieldSpace (2*span+1)
    change z.fieldSpace=max b.fieldSpace span at space
    change b.fieldSpace ≤ max s.fieldSpace (max (0+2*span+1) (0+1*span+1)) at room
    omega
end ANTLocal.Ch20.Berlekamp.TagFinish
end
