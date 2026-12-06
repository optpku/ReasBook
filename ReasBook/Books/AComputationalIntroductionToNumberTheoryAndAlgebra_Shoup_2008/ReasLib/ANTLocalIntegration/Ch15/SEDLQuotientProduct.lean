/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLQuotientPower
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTaggedOutput
import Mathlib.Tactic

/-! Finish division in the field and pass its natural representative to the tagged encoder. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLQuotient
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BitRAM hiding bank
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLElim.Control

def productMoves : List Cmd := [cp 217 180,cp 222 181,cp 218 182,cp 219 183,cp 223 184,cp 231 185,cp 232 186]
def quotientCode (pc : ℕ) : Program :=
  tape productMoves ++ (mulTape (pc+7) ++ SEDLOutput.successCode (pc+153))

set_option maxRecDepth 10000 in
theorem quotient_output_run {P : Program} {pc q w va B : ℕ} [Fact q.Prime] (U V : ZMod q) (m : Memory)
    (loc : Placed P pc (quotientCode pc)) (inv : Inverted m w va U V) (hw : 1≤w)
    (top : stopAt w≤B) (fit : 2*q≤2^w) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+200,z⟩ (7+mulTicks w+(30+42*w)) B ∧
      outputMatches z [1,((-U/V).val:ℤ)] ∧ P.getD (pc+200) .halt=.halt := by
  have whole := placed_append (xs:=tape productMoves) loc
  have rest := whole.2
  rw [show (tape productMoves).length=7 by rfl] at rest
  have phases := placed_append (xs:=mulTape (pc+7)) rest
  have tail := phases.2
  have ml : (mulTape (pc+7)).length=146 := by
    simp only [mulTape,List.length_append,ANTLocal.RandomIntRAM.deterministicCode,List.length_map]
    rfl
  rw [ml,Nat.add_assoc] at tail
  let a := eval productMoves m
  have enough : Fits B productMoves m := by
    simp [productMoves,Fits,Cmd.apply,Cmd.value,cp,Arg.read,Op.apply]
    exact ⟨safe _,safe _,safe _,safe _,safe _,safe _,safe _⟩
  have prep := execute P pc B m productMoves whole.1 enough safe
  have fr (j : ℕ) (lo : 186<j) : a j=m j := by
    apply Control.frame
    intro c hc
    simp only [productMoves,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [cp] <;> omega
  have ptr := inv.regs
  have cfg : CoefficientControls a (bank w 12) (bank w 30) (bank w 14) (bank w 16) 260 w := by
    constructor
    all_goals simp [a,productMoves,eval,Cmd.apply,Cmd.value,cp,Arg.read,Op.apply]
    all_goals first
      | exact ptr (217,bank w 12) (by simp [scalars])
      | exact ptr (222,bank w 30) (by simp [scalars])
      | exact ptr (218,bank w 14) (by simp [scalars])
      | exact ptr (219,bank w 16) (by simp [scalars])
      | exact ptr (223,260) (by simp [scalars])
      | exact ptr (231,w) (by simp [scalars])
      | exact ptr (232,2*w) (by simp [scalars])
      | exact ptr (240,0) (by simp [scalars])
      | exact ptr (241,1) (by simp [scalars])
      | exact ptr (242,260) (by simp [scalars])
  have geom : CoefficientLayout (bank w 12) (bank w 30) (bank w 14) (bank w 16) 260 w (envelope w) (stopAt w) B := by
    unfold bank envelope stopAt at *
    refine ⟨⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega),.inr (by omega)⟩,
      by omega,by omega,.inl (by omega)⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
      ⟨by omega,by omega,by omega,.inr (by omega),.inl (by omega)⟩,.inl (by omega),hw,by omega,by omega,by omega⟩
  have highWord {b k x : ℕ} (lo : 259≤b) (word : NaturalWord m b k x) : NaturalWord a b k x :=
    word.transport (fun j _ => fr _ (by omega))
  have num := highWord (by unfold bank; omega) inv.numerator
  have den := highWord (by unfold bank; omega) inv.inverse
  have modN := highWord (by decide) inv.modulus
  have hp : BinaryHeap (stopAt w) a := fun j lo hi => (fr j (by omega)) ▸ inv.heap j lo hi
  obtain ⟨z,ran,value,heap,frame⟩ := mul_run (-U) V⁻¹ phases.1 geom (by unfold bank stopAt at *; omega) cfg
    (num.fit_narrow (by omega) ((ZMod.val_lt _).trans_le (by omega))) den modN fit
    (by intro j hj; exact ⟨.inl (by unfold bank; omega),.inl (by unfold bank; omega)⟩)
    (by intro j hj; exact .inr (by unfold bank; omega)) hp (boundedPath_final prep)
  rw [←div_eq_mul_inv] at value
  have saved (j : ℕ) (lo : 128≤j) (small : j<259) : z j=a j :=
    frame j lo (.inl (by unfold bank; omega)) (.inl (by unfold bank; omega))
  have size : (-U/V).val.size≤w := Nat.size_le.mpr ((ZMod.val_lt _).trans_le (by omega : q≤2^w))
  have two : 2≤w := by
    have q2 := (Fact.out : Nat.Prime q).two_le
    by_contra! small
    have one : w=1 := by omega
    rw [one] at fit
    norm_num at fit
    omega
  obtain ⟨out,written,tag,halt⟩ := SEDLOutput.success_run tail ((saved _ (by decide) (by decide)).trans cfg.oReg)
    ((saved _ (by decide) (by decide)).trans cfg.uReg) value (by unfold bank; omega) (by omega)
    (by unfold bank stopAt at *; omega) (by unfold stopAt at top; omega) (boundedPath_final ran)
  exact ⟨out,boundedPath_mono (boundedPath_trans prep (boundedPath_trans ran written))
    (by change 7+(mulTicks w+(30+42*w))≤7+mulTicks w+(30+42*w); omega),tag,halt⟩

end ANTLocal.Ch15.SEDLQuotient
