/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTableGeometry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLControl
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLMul
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM

def negativePorts : List Control.Cmd := [Control.cp 193 180,Control.cp 215 181,Control.cp 192 182]
def negCall (pc:ℕ):Program:=Control.tape negativePorts ++ (mulTape (pc+3) ++ [assign (reg 195) 182])
def negTicks (w:ℕ):ℕ:=3+(mulTicks w+1)

private theorem neg_geometry {w src B:ℕ} (len:1≤w) (lo:stopAt w≤src)
    (end_:src+2*w≤B) : CoefficientLayout (bank w 10) src (bank w 12) (bank w 16) (bank w 4)
        w (envelope w) (stopAt w) B := by
  unfold bank envelope stopAt at *
  refine ⟨⟨⟨by omega,by omega,by omega,by omega,end_,by omega,.inl (by omega),.inr (by omega)⟩,
    by omega,by omega,.inl (by omega)⟩,
    ⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    ⟨by omega,by omega,by omega,.inr (by omega),.inl (by omega)⟩,.inl (by omega),len,by omega,by omega,by omega⟩

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 13000 in
/-- Compute the additive inverse of the selected row's old coefficient
before touching any of that row's cells. Reinstall the ordinary output
bank so the column loop can immediately reuse the same arithmetic tape. -/
theorem row_negative {P:Program} {pc q w src B:ℕ} [Fact q.Prime] {m:Memory} (a:ZMod q)
    (site:Placed P pc (negCall pc)) (len:1≤w) (lo:stopAt w≤src) (end_:src+2*w≤B)
    (minus:m 193=(bank w 10:ℤ)) (input:m 215=(src:ℤ)) (negative:m 192=(bank w 12:ℤ))
    (output:m 195=(bank w 14:ℤ)) (oldOut:m 182=(bank w 14:ℤ))
    (tmp:m 183=(bank w 16:ℤ)) (mod:m 184=(bank w 4:ℤ))
    (ww:m 185=(w:ℤ)) (tw:m 186=((2*w:ℕ):ℤ)) (c0:m regZero=0) (c1:m regOne=1) (seed:m regSeed=260)
    (arg:NaturalWord m src (2*w) a.val) (cached:NaturalWord m (bank w 10) w (-1:ZMod q).val)
    (divisor:NaturalWord m (bank w 4) w q) (fit:2*q≤2^w) (hp:BinaryHeap (stopAt w) m) (safe:StoreBound B m) :
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+150,z⟩ (negTicks w) B ∧
      NaturalWord z (bank w 12) (2*w) (-a).val ∧ BinaryHeap (stopAt w) z ∧
      ∀i,181< i → Outside i (bank w 12) (2*w) → Outside i (bank w 16) (2*w) → z i=m i := by
  obtain ⟨h1,rest⟩:=placed_append (xs:=Control.tape negativePorts) site
  have mlen:(mulTape (pc+3)).length=146:=rfl
  obtain ⟨mac,last⟩:=placed_append (xs:=mulTape (pc+3)) rest
  rw [mlen] at last
  let s:=Control.eval negativePorts m
  have fp : Control.Fits B negativePorts m:=by
    have b1:=safe 193
    have b2:=safe 215
    have b3:=safe 192
    simpa [negativePorts,Control.Fits,Control.Cmd.apply,Control.Cmd.value,Control.cp,Control.Arg.read,Control.Op.apply]
      using And.intro b1 (And.intro b2 b3)
  have head : BoundedPath P ⟨pc,m⟩ ⟨pc+3,s⟩ 3 B:=Control.execute P pc B m negativePorts h1 fp safe
  have sf (i:ℕ) (fresh:i≠180 ∧ i≠181 ∧ i≠182):s i=m i:= Control.frame _ _ _ (by
    intro c hc
    simp only [negativePorts,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl
    · exact fresh.1
    · exact fresh.2.1
    · exact fresh.2.2)
  have ctrl:CoefficientControls s (bank w 10) src (bank w 12) (bank w 16) (bank w 4) w:=by
    constructor
    · simpa [s,negativePorts,Control.eval,Control.Cmd.apply,Control.Cmd.value,Control.cp,Control.Arg.read,Control.Op.apply] using minus
    · simpa [s,negativePorts,Control.eval,Control.Cmd.apply,Control.Cmd.value,Control.cp,Control.Arg.read,Control.Op.apply] using input
    · simpa [s,negativePorts,Control.eval,Control.Cmd.apply,Control.Cmd.value,Control.cp,Control.Arg.read,Control.Op.apply] using negative
    all_goals apply (sf _ (by decide)).trans
    all_goals first|exact tmp|exact mod|exact ww|exact tw|exact c0|exact c1|exact seed
  have high (j:ℕ)(hj:259≤j):s j=m j:=sf _ (by omega)
  have hp':BinaryHeap (stopAt w) s:=by intro j l h;rw [high j l];exact hp j l h
  have geom:=neg_geometry len lo end_
  have sb:260≤src:=by unfold stopAt at lo;omega
  obtain ⟨v,work,new,hpV,mf⟩:=mul_run (q:=q) (-1:ZMod q) a mac geom
    (by unfold bank stopAt at *;omega) ctrl
    (cached.transport (fun j _=>high _ (by unfold bank;omega))) (arg.transport (fun j _=>high _ (by omega)))
    (divisor.transport (fun j _=>high _ (by unfold bank;omega))) fit
    (fun j h=>⟨.inl (by unfold bank;omega),.inl (by unfold bank;omega)⟩)
    (fun j _=>.inr (by unfold bank stopAt at *;omega)) hp' (boundedPath_final head)
  have low (j:ℕ) (l:182< j) (h:j<259):v j=m j :=
    (mf j (by omega) (.inl (by unfold bank;omega)) (.inl (by unfold bank;omega))).trans (sf j (by omega))
  have ptr:v 195=(bank w 14:ℤ):=(low _ (by decide) (by decide)).trans output
  let z:=Function.update v 182 (bank w 14:ℤ)
  have restore:BoundedPath P ⟨pc+149,v⟩ ⟨pc+150,z⟩ 1 B:=assign_path (last 0 (by simp)) (congrArg some ptr)
    (boundedPath_final work) (by have h:=safe 195;rw [output] at h;exact h)
  have zf (i:ℕ) (h:i≠182):z i=v i:=Function.update_of_ne h _ _
  refine ⟨z,boundedPath_trans head (boundedPath_trans work restore),?_,?_,?_⟩
  · simpa only [neg_one_mul] using new.transport (q:=z) (fun j _=>zf (bank w 12+j) (by unfold bank;omega))
  · intro i l h;rw [zf i (by omega)];exact hpV i l h
  · intro i l f t
    by_cases e:i=182
    · subst i;exact (Function.update_self ..).trans oldOut.symm
    · exact (zf i e).trans ((mf i (by omega) f t).trans (sf i (by omega)))
end ANTLocal.Ch15.SEDLElim
