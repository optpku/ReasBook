/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandInput
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff
namespace Load

def Stable (i : ℕ) : Prop := i%2=1 ∧ (149 < i ∧ i < 171 ∨ 181 < i)
abbrev keepK := 173
abbrev keepW := 175

def args := [NatCommand.constant 129 0,.constant 177 2,.load keepW bandH,.add 171 bandH 177,
  .load keepK 171,.add Transfer.source bandA 129,.constant Transfer.target 0,
  .add Transfer.count keepW 129,.constant Transfer.width 512,.mul Transfer.width Transfer.width wWord,
  .add Transfer.width Transfer.width 129]
def finishArgs := [NatCommand.add 0 keepK 129,.add 2 qWord 129,.add 4 keepW 129,
  .div 171 qWord 177,.mul 171 171 177]
def code (e even odd : ℕ) := controlCode args ++ (Transfer.fSegment (e+11) ++
  (controlCode finishArgs ++ [det (.branchNatEq 171 qWord even odd)]))

set_option maxHeartbeats 1800000 in
theorem run {F : Type*} [Field F] [Fintype F] (P : Program) (e even odd ret q w h a k : ℕ)
    (s : State F) (g : F[X]) (loc : Placed P e (code e even odd)) (pc : s.pc=e)
    (go : s.status=.running) (mem : FiniteMemory s) (char : s.naturals qWord=q) (bookW : s.naturals wWord=w)
    (pH : s.naturals bandH=h) (pA : s.naturals bandA=a) (hfar : 190≤h) (addr : a%2=1)
    (wd : s.naturals h=g.natDegree+1) (tag : s.naturals (h+2)=k)
    (widthFits : g.natDegree+1≤operandLimit w)
    (input : ∀ i,i < g.natDegree+1 → s.fields (a+2*i)=g.coeff i)
    (empty : ∀ i,operandLimit w ≤ i → s.fields (2*i)=0) :
    ∃ (n : ℕ) (z : State F) (scratch : List ℕ),DetPath P s z n ∧
      Banked (if q%2=0 then even else odd) ret z.fieldSpace (fun i => z.naturals (oddCell i))
        (fun i=>z.fields (oddCell i)) (withPriorCharge z.fieldOps (FieldRAM.initial (callerInput k q g scratch))) z ∧
      (∀ i,Stable i → z.naturals i=s.naturals i) ∧ (∀ i,z.fields (2*i+1)=s.fields (2*i+1)) ∧
      z.naturals keepW=g.natDegree+1 ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (a+2*operandLimit w+1) := by
  obtain ⟨prep,more⟩:=placed_append loc
  obtain ⟨copy,more⟩:=placed_append more
  obtain ⟨last,br⟩:=placed_append more
  let v:=controlState args s
  have start:DetPath P s v 11:=control_run P e args s prep pc go
  have h0 : h≠129 ∧ h≠177 ∧ h+2≠129 ∧ h+2≠177 ∧ h+2≠keepW ∧ h+2≠171 := by unfold keepW;omega
  have vp : v.pc=e+11 := by simp [v,args,Transfer.source,Transfer.target,Transfer.count,Transfer.width,keepW,keepK,bandH,bandA,wWord,Function.update_apply,controlState,NatCommand.apply,pc,Nat.add_assoc]
  have vk : v.naturals keepK=k := by
    simp (disch:=omega) [v,args,Transfer.source,Transfer.target,Transfer.count,Transfer.width,keepW,keepK,bandH,bandA,wWord,Function.update_apply,controlState,NatCommand.apply,NatCommand.effect,pH,tag,keepK,keepW,bandH,
      Function.update_of_ne,h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2.1,h0.2.2.2.2.2]
  have vw : v.naturals keepW=g.natDegree+1 := by
    simp (disch:=omega) [v,args,Transfer.source,Transfer.target,Transfer.count,Transfer.width,keepW,keepK,bandH,bandA,wWord,Function.update_apply,controlState,NatCommand.apply,NatCommand.effect,pH,wd,keepW,
      Function.update_of_ne,h0.1,h0.2.1]
  have preserved(i : ℕ)(hi : Stable i) : v.naturals i=s.naturals i := by
    unfold Stable at hi
    simp (disch:=omega) [v,args,Transfer.source,Transfer.target,Transfer.count,Transfer.width,keepW,keepK,bandH,bandA,wWord,Function.update_apply,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      keepK,keepW,bandH,Transfer.source,Transfer.target,Transfer.count,Transfer.width]
  have span : v.naturals Transfer.width=operandLimit w := by
    simp [v,args,Transfer.source,Transfer.target,Transfer.count,Transfer.width,keepW,keepK,bandH,bandA,wWord,Function.update_apply,controlState,NatCommand.apply,NatCommand.effect,bookW,operandLimit,pow_two,Nat.mul_assoc]
  have vv : v.naturals Transfer.count=g.natDegree+1 := by
    simp (disch:=omega) [v,args,Transfer.source,Transfer.target,Transfer.count,Transfer.width,keepW,keepK,bandH,bandA,wWord,Function.update_apply,controlState,NatCommand.apply,NatCommand.effect,pH,wd,Function.update_of_ne,
      h0.1,h0.2.1]
  obtain ⟨j,t,ran,tpc,tlive,replaced,frame,regs,ops,room⟩:=Transfer.coefficients P (e+11) v a 0
    (g.natDegree+1) (operandLimit w) copy vp go
    (by simp [v,args,Transfer.source,Transfer.target,Transfer.count,Transfer.width,keepW,keepK,bandH,bandA,wWord,Function.update_apply,controlState,NatCommand.apply,NatCommand.effect,pA]) (by rfl) vv span
    (by intro i j _ _;omega)
  have nreg(i : ℕ)(hi : 115 < i) : t.naturals i=v.naturals i:=regs i (.inr hi)
  have tK:= (nreg keepK (by decide)).trans vk
  have tW:= (nreg keepW (by decide)).trans vw
  have tQ:= (nreg qWord (by decide)).trans ((preserved qWord (by constructor <;> decide)).trans char)
  have tz : t.naturals 129=0:= (nreg 129 (by decide)).trans (by rfl)
  have t2 : t.naturals 177=2:= (nreg 177 (by decide)).trans (by rfl)
  let u:=controlState finishArgs t
  have fix : DetPath P t u 5:=control_run P (e+29) finishArgs t last tpc tlive
  have upc : u.pc=e+34 := by simp [u,finishArgs,controlState,NatCommand.apply,tpc,Nat.add_assoc]
  have cmp : u.naturals 171=(q/2)*2 := by simp [u,finishArgs,controlState,NatCommand.apply,NatCommand.effect,tQ,t2]
  have readq : u.naturals qWord=q := by simp [u,finishArgs,controlState,NatCommand.apply,NatCommand.effect,tQ]
  have instr:P[e+34]?=some (det (.branchNatEq 171 qWord even odd)):=br 0 (by simp)
  have route:=B2Machine.eq_branch_run P u instr upc tlive
  have cp : (if u.naturals 171=u.naturals qWord then even else odd)=(if q%2=0 then even else odd) := by
    by_cases even_ : q%2=0
    · rw [if_pos (by rw [cmp,readq];omega),if_pos even_]
    · rw [if_neg (by rw [cmp,readq];omega),if_neg even_]
  rw [cp] at route
  let z:State F:={u with pc:=if q%2=0 then even else odd}
  have path : DetPath P s z _ := (start.trans ran).trans (fix.trans route)
  have operand (i : ℕ) : z.fields (2*i)=(polynomialCoefficients g)[i]?.getD 0 := by
    by_cases hi : i < g.natDegree+1
    · have rd:=replaced i (hi.trans_le widthFits)
      simp only [Nat.zero_add,if_pos hi] at rd
      change t.fields (2*i)=_
      rw [rd,show v.fields (a+2*i)=g.coeff i from input i hi]
      simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
    · have off:(polynomialCoefficients g)[i]?=none:=List.getElem?_eq_none (by simp [polynomialCoefficients];omega)
      rw [off,Option.getD_none]
      change t.fields (2*i)=0
      by_cases small:i<operandLimit w
      · simpa [hi] using replaced i small
      · exact (frame _ (by intro j hj;omega)).trans (empty i (by omega))
  obtain ⟨ns,enc⟩:=bank_of_operand z _ ret q k g rfl tlive (finite_after_path path mem)
    (by simp [z,u,finishArgs,controlState,NatCommand.apply,NatCommand.effect,tK,tz])
    (by simp [z,u,finishArgs,controlState,NatCommand.apply,NatCommand.effect,tQ,tz])
    (by simp [z,u,finishArgs,controlState,NatCommand.apply,NatCommand.effect,tW,tz]) operand
  refine ⟨_,z,ns,path,enc,?_,?_,?_,ops,?_⟩
  · intro i hi
    have hir:115 < i:=by unfold Stable at hi;omega
    have h171:i≠171:=by unfold Stable at hi;omega
    have eq:z.naturals i=t.naturals i:=by
      simp (disch:=omega) [z,u,finishArgs,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
    exact eq.trans ((nreg _ hir).trans (preserved _ hi))
  · intro i
    exact frame _ (by intro j hj;omega)
  · simpa [z,u,finishArgs,controlState,NatCommand.apply,NatCommand.effect] using tW
  · exact room.trans (max_le_max_left _ (max_le le_rfl (by omega)))
end Load
end ANTLocal.Ch20.CantorZassenhaus
