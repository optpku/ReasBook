/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputMultiply
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)
open Ch3.SignedArithmetic (accurate accurate_seq)

def powTape (pc : ℕ) : Program :=
  [Instruction.branch .eq (.direct 218) (.constant 0) (pc+165)] ++
    (ANTLocal.RandomIntRAM.deterministicCode (accumulate.emit (pc+1)) ++
    [Instruction.arithmetic .sub (.direct 218) (.constant 1) (.direct 218),AKS.IntProgram.jump pc])
set_option maxHeartbeats 3000000 in
theorem accumLength : accurate accumulate :=
  accurate_seq (accurate_seq (fun _=>rfl) (accurate_seq (fun _=>rfl) (accurate_seq (fun _=>rfl) (fun _=>rfl))))
    (accurate_seq (fun _=>rfl) (fun _=>rfl))

theorem power_run (P:Program) (pc n w B y:ℕ) (loc:Placed P pc (powTape pc)) (yn:y<n) (hw:0<w) (space:2*n≤2^w) :
    ∀ (e x : ℕ) (m:Memory), x<n → ArithmeticReady n w B m →
      NaturalWord m (bank w 2) (2*w) x → NaturalWord m (bank w 1) (2*w) y → m 218=(e:ℤ) →
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+165,z⟩ (e*(accumCost w+3)+1) B ∧
        ArithmeticReady n w B z ∧ NaturalWord z (bank w 2) (2*w) (x*y^e%n) ∧ NaturalWord z (bank w 1) (2*w) y ∧
        z 218=0 ∧ ∀ j,188≤j→j≠218→(j<bank w 2 ∨bank w 5≤j)→z j=m j := by
  obtain ⟨head,other⟩:=placed_append (xs:=[Instruction.branch .eq (.direct 218) (.constant 0) (pc+165)]) loc
  change Placed P (pc+1) _ at other
  obtain ⟨body,tail⟩:=placed_append other
  have bodyLen : (ANTLocal.RandomIntRAM.deterministicCode (accumulate.emit (pc+1))).length=162:=accumLength _
  rw [bodyLen] at tail
  have compare : P.getD pc .halt=.branch .eq (.direct 218) (.constant 0) (pc+165):=head 0 (by simp)
  have dec : P.getD (pc+163) .halt=.arithmetic .sub (.direct 218) (.constant 1) (.direct 218):=tail 0 (by simp)
  have again : P.getD (pc+164) .halt=AKS.IntProgram.jump pc:=tail 1 (by simp)
  have op : Occurs P (pc+1) accumulate := fun i=>body i.val (by rw [bodyLen];exact i.isLt)
  intro e
  induction e with
  | zero =>
    intro x m xn s acc fac ctr
    have br:=branch_path compare (congrArg some ctr) (y:=0) rfl s.safe
    exact ⟨m,by simpa [comparison] using br,s,by simpa [Nat.mod_eq_of_lt xn] using acc,fac,ctr,fun _ _ _ _=>rfl⟩
  | succ e ih =>
    intro x m xn s acc fac ctr
    have br : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
      simpa [comparison,show (e:ℤ)+1≠0 by omega] using branch_path compare (congrArg some ctr) (y:=0) rfl s.safe
    obtain ⟨u,mul,env,res,facU,save⟩:=accumulate_run P (pc+1) n w B x y m op s acc fac xn yn hw space
    have ctrU : u 218=((e+1:ℕ):ℤ):=(save 218 (by decide) (.inl (by dsimp [bank];omega))).trans ctr
    let v:=Function.update u 218 (e:ℤ)
    have bound : e≤B := by have lim:=env.safe 218;rw [ctrU] at lim;change e+1≤B at lim;omega
    have lower : BoundedPath P ⟨pc+163,u⟩ ⟨pc+164,v⟩ 1 B :=
      registerWrite_path dec (congrArg some ctrU) (y:=1) rfl (by simp [arithmetic]) rfl env.safe bound
    have same (j:ℕ) (h:j≠218) : v j=u j := Function.update_of_ne h _ _
    have keep (j:ℕ) (h:259≤j) := same j (by omega)
    have ctrl : Ports v w := by
      constructor
      · intro i hi;exact (same _ (by omega)).trans (env.ctrl.bankPtr i hi)
      all_goals apply (same _ (by decide)).trans
      all_goals first|exact env.ctrl.width|exact env.ctrl.wide|exact env.ctrl.zero|exact env.ctrl.one|exact env.ctrl.seed
    have ready : ArithmeticReady n w B v := ⟨ctrl,env.modulus.transport (fun i _=>keep _ (by dsimp [bank];omega)),
      fun j lo hi=>by rw [keep _ lo];exact env.heap j lo hi,boundedPath_final lower,env.cap⟩
    have newAcc:=res.transport (fun i _=>keep (bank w 2+i) (by dsimp [bank];omega))
    have newFac:=facU.transport (fun i _=>keep (bank w 1+i) (by dsimp [bank];omega))
    obtain ⟨z,power,out,word,factor,zero,frame⟩:=ih (x*y%n) v (Nat.mod_lt _ (by omega)) ready newAcc newFac (Function.update_self ..)
    have math : (x*y%n)*y^e%n=x*y^(e+1)%n := by rw [Nat.mod_mul_mod,pow_succ];congr 1;ac_rfl
    exact ⟨z,boundedPath_mono (boundedPath_trans br (boundedPath_trans mul (boundedPath_trans lower
      (boundedPath_trans (jump_path again ready.safe) power)))) (by rw [Nat.succ_mul];omega),out,math ▸ word,factor,zero,
      fun j lo skip away=>(frame j lo skip away).trans ((same j skip).trans (save j lo away))⟩
end ANTLocal.Ch15.SEFProduct
