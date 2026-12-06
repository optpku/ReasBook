/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.AgendaFrame
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer
namespace Save

def set := [NatCommand.constant 145 0,.constant Copy.readH 4,.add Copy.writeH outputH 145,
  .constant Copy.readA 0,.add Copy.writeA outputA 145,.add Copy.nH 0 145,.add Copy.nA 2 145]
def code (e : ℕ):=controlCode set ++ Copy.code (e+7)

theorem run {F : Type*} [Field F] (P : Program) (e h a : ℕ) (ys : List (F[X]×ℕ)) (s : State F)
    (loc : Placed P e (code e)) (pc : s.pc=e) (live : s.status=.running)
    (whereH : s.naturals outputH=h) (whereA : s.naturals outputA=a) (wide : 190≤h) (ho : h%2=1) (ao : a%2=1)
    (n0 : s.naturals 0=(blockHeaders ys).length) (n2 : s.naturals 2=(blockData ys).length)
    (data : Tables s 4 0 (blockHeaders ys) (blockData ys)) :
    ∃ k z, DetPath P s z k ∧ z.pc=e+48 ∧ z.status=.running ∧
      Tables z h a (blockHeaders ys) (blockData ys) ∧
      (∀ i,i%2=0 ∨ 149 < i → (∀ j<(blockHeaders ys).length,i≠h+2*j) → z.naturals i=s.naturals i) ∧
      (∀ i,(∀ j<(blockData ys).length,i≠a+2*j) → z.fields i=s.fields i) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace≤max s.fieldSpace (a+2*(blockData ys).length+1) := by
  obtain ⟨conf,copy⟩:=placed_append loc
  let v:=controlState set s
  have path:DetPath P s v 7:=control_run P e set s conf pc live
  have start:v.pc=e+7:=by simp [v,set,controlState,NatCommand.apply,pc,Nat.add_assoc]
  have ports : Copy.Ports v 4 h 0 a (blockHeaders ys).length (blockData ys).length:=by
    constructor <;> simp [v,set,controlState,NatCommand.apply,NatCommand.effect,whereH,whereA,n0,n2]
  have keep(i : ℕ)(hi:i%2=0 ∨ 149 < i) : v.naturals i=s.naturals i:=by
    simp (disch:=omega) [v,set,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      Copy.readH,Copy.writeH,Copy.readA,Copy.writeA,Copy.nH,Copy.nA]
  have copyIn : Tables v 4 0 (blockHeaders ys) (blockData ys):=
    ⟨fun i hi=>(keep _ (.inl (by omega))).trans (data.words i hi),data.fields⟩
  obtain ⟨k,z,ran,pcz,livez,table,nat,field,op,space⟩:=Copy.run P (e+7) 4 h 0 a _ _ v copy start live
    ports copyIn (.inl (by omega)) (fun i _=>.inl (by omega)) (by omega) (by
      rintro r (rfl|rfl|rfl) <;> simp only [Copy.readA,Copy.writeA,Copy.nA] <;> omega) (by omega)
  refine ⟨_,z,path.trans ran,pcz,livez,table,?_,field,op,?_⟩
  · intro i hi off
    exact (nat _ (by unfold MetaCell;omega) off).trans (keep _ hi)
  · exact space.trans (max_le_max_left _ (max_le (by omega) le_rfl))
end Save
end ANTLocal.Ch20.CantorZassenhaus
