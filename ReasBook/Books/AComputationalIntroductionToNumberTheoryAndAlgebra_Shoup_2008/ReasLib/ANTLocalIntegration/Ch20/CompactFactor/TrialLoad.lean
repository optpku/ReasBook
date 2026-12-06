/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Packed
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Prepare
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def expansionControls : List NatCommand :=
  [.constant indexReg 20000,.add indexReg indexReg slotAdr,.load moveCount indexReg,.copy moveSrc slotAdr,
   .copy moveDst poolReg,.add currentWidthReg moveCount ctlOne,.copy currentAddrReg poolReg,
   .store sizesReg currentWidthReg]

def expansionCode (e : ℕ) : Program := controlCode expansionControls ++
  (deterministic (moveCode (e+8)) ++ [det (.fieldConst moveDst 1)])

/-- Load one compact row into the single full-width staging slot used by the
trace and characteristic-odd kernels. The missing monic coefficient is
written by a field-constant instruction. All other agenda records survive. -/
theorem expand_run {F : Type*} [Field F] (P : Program) (s : State F) (e W k q n R : ℕ)
    (p : F[X]) (loc : Placed P e (expansionCode e)) (pc : s.pc=e) (live : s.status=.running)
    (ctl : AgendaControls s W k q 0 n) (slot : s.naturals slotAdr=R)
    (hm : p.Monic) (fits : p.natDegree+1 ≤ W) (apart : 128*W+W ≤ R)
    (tag : s.naturals (tagAddress R)=p.natDegree)
    (coeffs : ∀ i < p.natDegree,s.fields (R+i)=p.coeff i) :
    ∃ ticks z, DetPath P s z ticks ∧ z.pc=e+15 ∧ z.status=.running ∧
      AgendaControls z W k q 0 n ∧ SlotControls z W 0 p.natDegree ∧ FactorSlot z W 0 p ∧
      z.naturals slotAdr=R ∧ z.naturals binaryWidthReg=s.naturals binaryWidthReg ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (R+p.natDegree) ∧
      (∀ j,j < 128*W ∨ 128*W+p.natDegree+1 ≤ j → z.fields j=s.fields j) ∧
      ∀ i, 427 ≤ i → i≠10000 → z.naturals i=s.naturals i := by
  obtain ⟨commands,tail⟩ := placed_append loc
  obtain ⟨placedCopy,last⟩ := placed_append tail
  let u := controlState expansionControls s
  have step := control_run P e expansionControls s commands pc live
  have aux : u.naturals = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s.naturals indexReg (tagAddress R))
      moveCount p.natDegree) moveSrc R) moveDst (128*W)) currentWidthReg (p.natDegree+1))
      currentAddrReg (128*W)) 10000 (p.natDegree+1) := by
    funext i
    have neq : 20000+R≠indexReg := by dsimp [indexReg]; omega
    change s.naturals (20000+R)=p.natDegree at tag
    simp [u,expansionControls,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
      slot,ctl.pool,ctl.one,ctl.zero,ctl.sizes,tag,tagAddress,Function.update_of_ne,neq]
  have ua : MoveAt u (e+8) R (128*W) p.natDegree := by
    refine ⟨?_,live,?_,?_,?_,?_,?_⟩
    · simp [u,expansionControls,controlState,NatCommand.apply,pc]
    all_goals simp [aux,ctl.zero,ctl.one]
  obtain ⟨v,moved,va,vf,vo,vs,rows,rest⟩ := move_run P _ _ _ _ u placedCopy ua (.inr (by omega))
  have finish : P[e+14]?=some (det (.fieldConst moveDst 1)) := last 0 (by simp)
  let z := FieldRAM.nextField v (128*W+p.natDegree) (1:F) [] 0
  have write : DetPath P v z 1 := by
    have loc' : P[v.pc]?=some (det (.fieldConst moveDst 1)) := by rw [va.pc];exact finish
    apply DetPath.one loc'
    simp [FieldRAM.step,va.running,det_fetch loc',va.dst,z]
  have other (i : ℕ) (x : i≠moveSrc) (y : i≠moveDst) (n : i≠moveCount) :
      z.naturals i=u.naturals i := vf i x y n
  have regs (i : ℕ) (h : i∈[strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne]) :
      z.naturals i=s.naturals i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [other _ (by decide) (by decide) (by decide),aux] <;> simp
  have cw : z.naturals currentWidthReg=p.natDegree+1 := by
    rw [other _ (by decide) (by decide) (by decide),aux];simp
  have addr : z.naturals currentAddrReg=128*W := by
    rw [other _ (by decide) (by decide) (by decide),aux];simp
  have width : z.naturals (widthAddress 0)=p.natDegree+1 := by
    rw [other _ (by decide) (by decide) (by decide),aux];simp
  refine ⟨_,z,step.trans (moved.trans write),?_,va.running,ctl.transport regs,⟨by simpa [poolAddress] using addr,cw⟩,
    ⟨width,fits,?_⟩,?_,?_,vo,?_,?_,?_⟩
  · have vip : v.pc=e+14 := va.pc
    simp [z,FieldRAM.nextField,FieldRAM.touch,vip]
  · intro j hj
    change (Function.update v.fields (128*W+p.natDegree) (1:F)) (128*W+0*W+j)=p.coeff j
    simp only [Nat.zero_mul,Nat.add_zero]
    by_cases top : j=p.natDegree
    · subst j; rw [Function.update_self,coeff_natDegree];exact hm.symm
    · rw [Function.update_of_ne (by omega),rows _ (by omega)]
      exact coeffs j (by omega)
  · rw [other _ (by decide) (by decide) (by decide),aux];simpa using slot
  · rw [other _ (by decide) (by decide) (by decide),aux];simp
  · change max v.fieldSpace (128*W+p.natDegree+1) ≤ _
    change v.fieldSpace ≤ max s.fieldSpace (max (R+p.natDegree) (128*W+p.natDegree)) at vs
    omega
  · intro j bounds
    change Function.update v.fields (128*W+p.natDegree) (1:F) j=_
    rw [Function.update_of_ne (by omega),rest _ (by omega)];rfl
  · intro i hi small
    have ex : i≠moveSrc ∧ i≠moveDst ∧ i≠moveCount ∧ i≠indexReg ∧ i≠currentWidthReg ∧ i≠currentAddrReg := by
      dsimp only [moveSrc,moveDst,moveCount,indexReg,currentWidthReg,currentAddrReg];omega
    rcases ex with ⟨x,y,n,j,m,k⟩
    rw [other _ x y n,aux]
    simp [Function.update_of_ne,x,y,n,j,m,k,small]

end ANTLocal.Ch20.CompactFactor
end
