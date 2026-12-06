/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RowUpdate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine
open ANTLocal.Ch20.Berlekamp.B2Machine
open scoped BigOperators

abbrev tablePtr := 701
abbrev degreeReg := 702
abbrev vectorPtr := 703
abbrev rowsLeft := 704

def dotPorts : List NatCommand := [.copy rowSource tablePtr,.copy rowTarget vectorPtr,.copy rowRemaining degreeReg]
def dotNext : List NatCommand := [.add tablePtr tablePtr degreeReg,.add drawPtr drawPtr ctlOne,
  .sub rowsLeft rowsLeft ctlOne]
def dotCode (e : ℕ) : Program :=
  [det (.branchNatEq rowsLeft ctlZero (e+15) (e+1))] ++ (controlCode dotPorts ++
    (rowUpdateCode (e+4) ++ (controlCode dotNext ++ [det (.jump e)])))

structure DotAt {F : Type*} (s : State F) (e src factor dst temp d n : ℕ) : Prop where
  pc : s.pc=e
  go : s.status=.running
  mat : s.naturals tablePtr=src
  coeff : s.naturals drawPtr=factor
  out_ : s.naturals vectorPtr=dst
  scratch : s.naturals scalarTempReg=temp
  width : s.naturals degreeReg=d
  left : s.naturals rowsLeft=n
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1

def dotTouched (i : ℕ) := i=tablePtr ∨ i=drawPtr ∨ i=rowsLeft ∨ i=rowSource ∨ i=rowTarget ∨ i=rowRemaining

/-- One dot-product row on d simultaneous columns, with two field operations per column. -/
theorem dot_one {F : Type*} [Field F] (P : Program) (e src coef dst temp d n : ℕ) (s : State F)
    (loc : Placed P e (dotCode e)) (atS : DotAt s e src coef dst temp d (n+1))
    (apart : src+d≤dst ∨ dst+d≤src) (fd : coef<dst ∨ dst+d≤coef)
    (td : temp<dst ∨ dst+d≤temp) (ts : temp<src ∨ src+d≤temp) (tf : temp≠coef) :
    ∃ ticks z, DetPath P s z ticks ∧ DotAt z e (src+d) (coef+1) dst temp d n ∧
      (∀ i,¬dotTouched i → z.naturals i=s.naturals i) ∧
      (∀ j<d,z.fields (dst+j)=s.fields (dst+j)+s.fields coef*s.fields (src+j)) ∧
      (∀ j,(j<dst ∨ dst+d≤j) → j≠temp → z.fields j=s.fields j) ∧
      z.fieldOps=s.fieldOps+2*d ∧ z.fieldSpace≤max s.fieldSpace (max (src+d) (max (dst+d) (max (coef+1) (temp+1)))) := by
  obtain ⟨guard,tail⟩:=placed_append loc
  obtain ⟨pre,tail⟩:=placed_append tail
  obtain ⟨row,tail⟩:=placed_append tail
  obtain ⟨next,last⟩:=placed_append tail
  have br := eq_branch_run P s (show P[e]?=some (det (.branchNatEq rowsLeft ctlZero (e+15) (e+1))) from
    by simpa using guard 0 (by simp)) atS.pc atS.go
  rw [if_neg (by rw [atS.left,atS.zero];omega)] at br
  let t : State F := {s with pc:=e+1}
  let u:=controlState dotPorts t
  have p1 : DetPath P t u 3:=control_run P (e+1) dotPorts t pre rfl atS.go
  have atU:RowAt u (e+4) src dst coef temp d := by
    constructor <;> simp [u,t,dotPorts,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
      atS.mat,atS.out_,atS.coeff,atS.scratch,atS.width,atS.zero,atS.one,atS.go]
  obtain ⟨v,p2,atV,frame,cost,room,values,keep⟩ :=
    row_update_run P (e+4) src dst coef temp d u row atU apart fd td ts tf
  let y:=controlState dotNext v
  have p3 : DetPath P v y 3:=control_run P (e+11) dotNext v next atV.pc atV.live
  have yp:y.pc=e+14:=by simp [y,dotNext,controlState,NatCommand.apply,atV.pc,Nat.add_assoc]
  have back := jump_run P y (show P[e+14]?=some (det (.jump e)) from last 0 (by simp)) yp atV.live
  let z : State F:={y with pc:=e}
  have reg(i)(a:i≠rowSource)(b:i≠rowTarget)(c:i≠rowRemaining) : v.naturals i=s.naturals i := by
    rw [frame i a b c]
    simp [u,t,dotPorts,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,a,b,c]
  have rt := (reg tablePtr (by decide) (by decide) (by decide)).trans atS.mat
  have rd := (reg degreeReg (by decide) (by decide) (by decide)).trans atS.width
  have rc := (reg drawPtr (by decide) (by decide) (by decide)).trans atS.coeff
  have rl := (reg rowsLeft (by decide) (by decide) (by decide)).trans atS.left
  have ro := (reg ctlOne (by decide) (by decide) (by decide)).trans atS.one
  refine ⟨_,z,br.trans (p1.trans (p2.trans (p3.trans back))),?_,?_,values,keep,cost,room⟩
  · constructor
    · rfl
    · exact atV.live
    · simp [z,y,dotNext,controlState,NatCommand.apply,NatCommand.effect,rt,rd]
    · simp [z,y,dotNext,controlState,NatCommand.apply,NatCommand.effect,rc,ro]
    · exact (reg vectorPtr (by decide) (by decide) (by decide)).trans atS.out_
    · exact (reg scalarTempReg (by decide) (by decide) (by decide)).trans atS.scratch
    · exact rd
    · simp [z,y,dotNext,controlState,NatCommand.apply,NatCommand.effect,rl,ro]
    · exact (reg ctlZero (by decide) (by decide) (by decide)).trans atS.zero
    · exact ro
  · intro i hi
    simp only [dotTouched,not_or] at hi
    rcases hi with ⟨a,b,c,h,k,l⟩
    simp [z,y,dotNext,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,a,b,c,reg i h k l]

end ANTLocal.Ch20.FastFactor
end
