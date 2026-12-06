/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Tape
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation EDFMachine Berlekamp.B2Machine
variable {F : Type*} [Field F] [Fintype F]

theorem select_done_at (P : Program) (sites : AgendaSites P) (extra : ℕ) (f : F[X]) (k : ℕ) (s : State F) (done : List F[X])
    (h : Active f k s done [] headPC extra) :
    DetPath P s {s with pc:=finishPC} 1 := by
  obtain ⟨gate,_⟩ := placed_append sites.select
  have hit : P[headPC]?=some (det (.branchNatEq slotAdr stopAdr finishPC 61)) := by
    simpa using gate 0 (by simp)
  have ex : extent done=f.natDegree := by simpa [extent] using h.agenda.totalDegree
  have eq := eq_branch_run _ s hit h.pc h.live
  rw [if_pos (by rw [h.cursor,h.limit,ex])] at eq
  exact eq

/-- Physical selection decodes the degree at the current compact address.
A leaf advances by that degree; a nonleaf enters the expansion code. -/

theorem select_done (odd : Bool) (f : F[X]) (k : ℕ) (s : State F) (done : List F[X])
    (h : Active f k s done []) :
    DetPath (tape odd) s {s with pc:=finishPC} 1 :=
  select_done_at (tape odd) (sites odd).agenda 0 f k s done h

theorem select_next_at (P : Program) (sites : AgendaSites P) (extra : ℕ) (f : F[X]) (k : ℕ) (s : State F) (done tail : List F[X])
    (p : F[X]) (h : Active f k s done (p::tail) headPC extra) (sf : Squarefree f) (hk : 0 < k)
    (common : ∀ g : F[X], Irreducible g → g∣f → g.natDegree=k) :
    if p.natDegree=k then
      ∃ ticks z, 0 < ticks ∧ DetPath P s z ticks ∧ Active f k z (done++[p]) tail headPC extra ∧ z.fieldOps=s.fieldOps
    else
      ∃ ticks z, 0 < ticks ∧ DetPath P s z ticks ∧ z.pc=expandPC ∧
        Active f k z done (p::tail) expandPC extra ∧ z.fieldOps=s.fieldOps := by
  let R := B f+extent done
  have proper := (h.agenda.positive p (by simp)).2
  have total : extent done+p.natDegree+extent tail=f.natDegree := by simpa [extent,Nat.add_assoc] using h.agenda.totalDegree
  have records := (records_append s done (p::tail) _).mp h.pool
  have tag : s.naturals (tagAddress R)=p.natDegree := records.2.1
  obtain ⟨gate,rest⟩ := placed_append sites.select
  obtain ⟨ctrl,endCode⟩ := placed_append rest
  have g0 : P[headPC]?=some (det (.branchNatEq slotAdr stopAdr finishPC 61)) := by simpa using gate 0 (by simp)
  have g1 : P[64]?=some (det (.branchNatEq leftLen commonReg 65 expandPC)) := endCode 0 (by decide)
  have g2 : P[65]?=some (det (.natAdd slotAdr slotAdr leftLen)) := endCode 1 (by decide)
  have g3 : P[66]?=some (det (.natAdd leafCount leafCount ctlOne)) := endCode 2 (by decide)
  have g4 : P[67]?=some (det (.jump headPC)) := endCode 3 (by decide)
  have begin := eq_branch_run P s g0 h.pc h.live
  rw [if_neg (by rw [h.cursor,h.limit];omega)] at begin
  let t := {s with pc:=61}
  let x := controlState selectWidth t
  have set := control_run P 61 selectWidth t ctrl rfl h.live
  have xpc : x.pc=64 := rfl
  have natx : x.naturals=Function.update (Function.update s.naturals indexReg (tagAddress R)) leftLen p.natDegree := by
    change s.naturals (20000+R)=p.natDegree at tag
    have low : 20000+R≠indexReg := by dsimp [indexReg];omega
    simp [x,t,selectWidth,controlState,NatCommand.apply,NatCommand.effect,h.cursor,tagAddress,R,Function.update_of_ne,
      show (20000+(B f+extent done))≠indexReg from low,tag]
  have keepX (i : ℕ) (a : i≠indexReg) (b : i≠leftLen) : x.naturals i=s.naturals i := by
    rw [natx,Function.update_of_ne b,Function.update_of_ne a]
  have haveWidth : x.naturals leftLen=p.natDegree := by rw [natx,Function.update_self]
  have commonX := (keepX commonReg (by decide) (by decide)).trans h.controls.common
  have cursor := (keepX slotAdr (by decide) (by decide)).trans h.cursor
  have count := (keepX leafCount (by decide) (by decide)).trans h.count
  have one := (keepX ctlOne (by decide) (by decide)).trans h.controls.one
  have decision := eq_branch_run P x g1 xpc h.live
  have cfgX : AgendaControls x (f.natDegree+1) k (Fintype.card F) 0 1 := by
    apply h.controls.transport
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keepX _ (by decide) (by decide)
  have table : Records x (B f) (done++p::tail) :=
    records_frame _ _ _ _ h.pool (fun g hg => (h.agenda.positive g hg).2)
      (fun _ _ _ => rfl) (fun i _ _ => keepX _ (by dsimp [tagAddress,indexReg];omega) (by dsimp [tagAddress,leftLen];omega))
  by_cases leaf : p.natDegree=k
  · rw [if_pos leaf]
    rw [if_pos (haveWidth.trans (leaf.trans commonX.symm))] at decision
    let a := {x with pc:=65}
    let b := FieldRAM.nextNat a slotAdr (R+p.natDegree)
    let c := FieldRAM.nextNat b leafCount (done.length+1)
    let z := {c with pc:=headPC}
    have sc : DetPath P a b 1 := by
      have ap : a.pc=65 := rfl
      have al : a.status=.running := h.live
      have ac : a.naturals slotAdr=R := cursor
      have aw : a.naturals leftLen=p.natDegree := haveWidth
      exact DetPath.one g2 (by simp [b,FieldRAM.step,ap,al,det_fetch g2,ac,aw])
    have bc : DetPath P b c 1 := DetPath.one g3 (by
      have bn : b.naturals leafCount=done.length := by change Function.update x.naturals slotAdr (R+p.natDegree) leafCount=_;simpa using count
      have bo : b.naturals ctlOne=1 := by change Function.update x.naturals slotAdr (R+p.natDegree) ctlOne=_;simpa using one
      have bl : b.status=.running := h.live
      have bp : b.pc=66 := rfl
      simp [c,FieldRAM.step,bl,bp,det_fetch g3,bn,bo])
    have ret := jump_run P c g4 rfl h.live
    have path := begin.trans (set.trans (decision.trans (sc.trans (bc.trans ret))))
    have keep (i : ℕ) (a0 : i≠slotAdr) (b0 : i≠leafCount) : z.naturals i=x.naturals i := by
      change Function.update (Function.update x.naturals slotAdr (R+p.natDegree)) leafCount (done.length+1) i=_
      rw [Function.update_of_ne b0,Function.update_of_ne a0]
    have rearrange : (done++[p])++tail=done++p::tail := by simp
    have cfg : AgendaControls z (f.natDegree+1) k (Fintype.card F) 0 1 := by
      apply cfgX.transport
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide) (by decide)
    refine ⟨_,z,by decide,path,⟨rfl,h.live,cfg,?_,?_,?_,?_,
      h.agenda.step_leaf (h.agenda.current_leaf sf hk common leaf) leaf,?_,h.zeroGap,finite_after path h.memory,h.space⟩,rfl⟩
    · change Function.update (Function.update x.naturals slotAdr (R+p.natDegree)) leafCount (done.length+1) slotAdr=_
      simp [R,extent,Nat.add_assoc]
    · exact (keep _ (by decide) (by decide)).trans ((keepX _ (by decide) (by decide)).trans h.limit)
    · change Function.update b.naturals leafCount (done.length+1) leafCount=_
      simp
    · exact (keep _ (by decide) (by decide)).trans ((keepX _ (by decide) (by decide)).trans h.width)
    · rw [rearrange]
      exact records_frame _ _ _ _ table (fun g hg => (h.agenda.positive g hg).2) (fun _ _ _ => rfl)
        (fun i _ _ => keep _ (by dsimp [tagAddress,slotAdr];omega) (by dsimp [tagAddress,leafCount];omega))
  · rw [if_neg leaf]
    rw [if_neg (by rw [haveWidth,commonX];exact leaf)] at decision
    let z := {x with pc:=expandPC}
    have path := begin.trans (set.trans decision)
    have mem : FiniteMemory z := finite_after path h.memory
    have cfgZ : AgendaControls z (f.natDegree+1) k (Fintype.card F) 0 1 := cfgX.transport (fun _ _ => rfl)
    have tabZ := records_frame x z _ _ table (fun g hg => (h.agenda.positive g hg).2) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    refine ⟨_,z,by decide,path,rfl,⟨rfl,h.live,cfgZ,cursor,?_,count,?_,h.agenda,tabZ,h.zeroGap,?_,h.space⟩,rfl⟩
    · exact (keepX _ (by decide) (by decide)).trans h.limit
    · exact (keepX _ (by decide) (by decide)).trans h.width
    · exact mem

theorem select_next (odd : Bool) (f : F[X]) (k : ℕ) (s : State F) (done tail : List F[X])
    (p : F[X]) (h : Active f k s done (p::tail)) (sf : Squarefree f) (hk : 0 < k)
    (common : ∀ g : F[X], Irreducible g → g∣f → g.natDegree=k) :
    if p.natDegree=k then
      ∃ ticks z, 0 < ticks ∧ DetPath (tape odd) s z ticks ∧ Active f k z (done++[p]) tail ∧ z.fieldOps=s.fieldOps
    else
      ∃ ticks z, 0 < ticks ∧ DetPath (tape odd) s z ticks ∧ z.pc=expandPC ∧
        Active f k z done (p::tail) expandPC ∧ z.fieldOps=s.fieldOps :=
  select_next_at (tape odd) (sites odd).agenda 0 f k s done tail p h sf hk common

end ANTLocal.Ch20.CompactFactor
end
