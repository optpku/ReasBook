/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Tape
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.CallerBoot
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine Berlekamp.B2Machine CantorZassenhaus

/-- Install the first degree-sized record after determining the field width.
The public input supplies exactly the common degree, cardinality, and dense f. -/
theorem enter_caller_at {F : Type*} [Field F] [Fintype F] (P : Program) (sites : AgendaSites P) (extra : ℕ) (f : F[X]) (k : ℕ) (hm : f.Monic)
    (hd : 0 < f.natDegree) (scratch : List ℕ) :
    ∃ ticks s, DetPath P (FieldRAM.initial (callerInput k (Fintype.card F) f scratch)) s ticks ∧
      Active f k s [] [f] headPC extra ∧ s.fieldOps=0 := by
  let d := f.natDegree
  let W := d+1
  let q := Fintype.card F
  obtain ⟨s,start,pc,run,free,space,controls,gap,_,coeffs⟩ := caller_boot P f k q scratch sites.start
  obtain ⟨t,clock,pc1,live1,width,reg,field,cost,size⟩ :=
    width_all_fields P 20 q s sites.width pc run controls.card Fintype.card_pos controls.zero controls.one
  have cfg : AgendaControls t W k q 0 1 := by
    apply controls.transport
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reg _ (by decide) (by decide) (by decide)
  obtain ⟨prep,tail⟩ := placed_append sites.init
  obtain ⟨copy,last⟩ := placed_append tail
  let u := controlState rootPorts t
  have set := control_run P 27 rootPorts t prep pc1 live1
  let H := tagAddress (B f)
  have no (i : ℕ) (h : i < 20000) : i≠H := by dsimp [H,tagAddress];omega
  have uN : u.naturals = Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update t.naturals
      slotAdr (B f)) leftLen d) stopAdr (B f+d)) leafCount 0) indexReg H) H d)
      moveSrc (128*W)) moveDst (B f)) moveCount d := by
    funext i
    have wd : W-1=d := Nat.add_sub_cancel d 1
    have ar : 160*W=B f := rfl
    simp only [u,rootPorts,NatCommand.copy,controlState,List.foldl_cons,List.foldl_nil,NatCommand.apply,NatCommand.effect]
    simp [cfg.stride,cfg.one,cfg.zero,cfg.pool,wd,ar,Function.update_of_ne,
      show (poolReg:ℕ)≠H from no _ (by decide),show (ctlZero:ℕ)≠H from no _ (by decide),
      show (slotAdr:ℕ)≠H from no _ (by decide),show (leftLen:ℕ)≠H from no _ (by decide),
      show 20000+B f=H from rfl]
  have mp : MoveAt u 38 (128*W) (B f) d := by
    refine ⟨?_,live1,?_,?_,?_,?_,?_⟩
    · simp [u,rootPorts,controlState,NatCommand.apply,pc1]
    all_goals simp [uN,Function.update_of_ne,no _ (by decide : ctlZero < 20000),
      no _ (by decide : ctlOne < 20000),cfg.zero,cfg.one]
  obtain ⟨v,moved,atV,keep,fee,room,rows,unaffected⟩ :=
    move_run P 38 (128*W) (B f) d u copy mp (.inl (by dsimp [B,poolStart,W,d];omega))
  have jump : P[44]?=some (det (.jump headPC)) := last 0 (by change 0 < 16;decide)
  have ret := jump_run P v jump atV.pc atV.running
  let z := {v with pc:=headPC}
  have path := start.trans (clock.trans (set.trans (moved.trans ret)))
  have vn (i : ℕ) (a : i≠moveSrc) (b : i≠moveDst) (c : i≠moveCount) : z.naturals i=u.naturals i := keep i a b c
  have cfg' : AgendaControls z W k q 0 1 := by
    apply cfg.transport
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [vn _ (by decide) (by decide) (by decide),uN] <;>
      simp [Function.update_of_ne,no _ (by decide : strideReg < 20000),no _ (by decide : commonReg < 20000),
        no _ (by decide : cardReg < 20000),no _ (by decide : poolReg < 20000),no _ (by decide : totalReg < 20000),
        no _ (by decide : doneReg < 20000),no _ (by decide : sizesReg < 20000),
        no _ (by decide : ctlZero < 20000),no _ (by decide : ctlOne < 20000)]
  refine ⟨_,z,path,⟨rfl,atV.running,cfg',?_,?_,?_,?_,FactorAgenda.initial hm hd,?_,?_,
    finite_after path (FiniteMemory.initial _),?_⟩,fee.trans (cost.trans free)⟩
  · rw [vn _ (by decide) (by decide) (by decide),uN]
    simp [extent,Function.update_of_ne,no _ (by decide : slotAdr < 20000)]
  · rw [vn _ (by decide) (by decide) (by decide),uN]
    simp [Function.update_of_ne,no _ (by decide : stopAdr < 20000),d]
  · rw [vn _ (by decide) (by decide) (by decide),uN]
    simp [Function.update_of_ne,no _ (by decide : leafCount < 20000)]
  · rw [vn _ (by decide) (by decide) (by decide),uN]
    simpa [Function.update_of_ne,no _ (by decide : binaryWidthReg < 20000)] using width
  · refine ⟨?_,?_,trivial⟩
    · change z.naturals H=d
      rw [vn _ (no _ (by decide)).symm (no _ (by decide)).symm (no _ (by decide)).symm,uN]
      simp [Function.update_of_ne,(no moveSrc (by decide)).symm,(no moveDst (by decide)).symm,
        (no moveCount (by decide)).symm]
    · intro j hj
      change v.fields (B f+j)=_
      rw [rows j hj,show u.fields (128*W+j)=t.fields (128*W+j) from rfl,field]
      exact coeffs j (by omega)
  · intro j lo hi
    change v.fields j=_
    rw [unaffected _ (.inl (by dsimp [B,poolStart] at *;omega)),show u.fields j=t.fields j from rfl,field]
    exact gap j lo hi
  · change v.fieldSpace ≤ cap f+extra
    change v.fieldSpace ≤ max t.fieldSpace (max (128*W+d) (B f+d)) at room
    rw [size] at room
    dsimp only [cap,B,poolStart,W,d] at room ⊢
    omega

theorem enter_caller {F : Type*} [Field F] [Fintype F] (odd : Bool) (f : F[X]) (k : ℕ) (hm : f.Monic)
    (hd : 0 < f.natDegree) (scratch : List ℕ) :
    ∃ ticks s, DetPath (tape odd) (FieldRAM.initial (callerInput k (Fintype.card F) f scratch)) s ticks ∧
      Active f k s [] [f] ∧ s.fieldOps=0 :=
  enter_caller_at (tape odd) (sites odd).agenda 0 f k hm hd scratch

theorem caller_nil {F : Type*} [Field F] (k q : ℕ) (f : F[X]) :
    callerInput k q f [] = polynomialInput [k,q] [f] := by
  simp [callerInput,polynomialInput]

theorem enter {F : Type*} [Field F] [Fintype F] (odd : Bool) (f : F[X]) (k : ℕ) (hm : f.Monic)
    (hd : 0 < f.natDegree) :
    ∃ ticks s, DetPath (tape odd) (FieldRAM.initial (polynomialInput [k,Fintype.card F] [f])) s ticks ∧
      Active f k s [] [f] ∧ s.fieldOps=0 := by
  simpa only [caller_nil] using enter_caller odd f k hm hd []

end ANTLocal.Ch20.CompactFactor
end
