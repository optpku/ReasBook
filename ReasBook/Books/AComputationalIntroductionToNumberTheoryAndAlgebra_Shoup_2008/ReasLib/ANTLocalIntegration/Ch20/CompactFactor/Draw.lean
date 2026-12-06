/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Transport
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SampleRound
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine Berlekamp.B2Machine EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting
open scoped ENNReal
variable {F : Type*} [Field F] [Fintype F]

structure Sampled (f p : F[X]) (k n : ℕ) (start : State F) (done tail : List F[X])
    (u : State F × ℕ) (a : Fin p.natDegree → F) (extra : ℕ := 0) : Prop where
  pc : u.1.pc=trialPC
  resident : Active f k u.1 done (p::tail) trialPC extra
  draws : u.2=n+p.natDegree
  field : u.1.fieldOps=start.fieldOps
  width : u.1.naturals currentWidthReg=p.natDegree+1
  ports : TracePorts u.1 p.natDegree
  mem : TraceMemory u.1 p.natDegree p (ANTLocal.Ch18.boundedPolynomial a) 0
  count : u.1.naturals 131=fieldWidth F*k

set_option maxHeartbeats 1200000 in
theorem draw_round_at (P : Program) (sites : AgendaSites P) (extra : ℕ) (f p : F[X]) (k n : ℕ) (s : State F) (done tail : List F[X])
    (h : Active f k s done (p::tail) headPC extra) (large : k < p.natDegree) (sf : Squarefree f) (hk : 0 < k)
    (common : ∀ g : F[X], Irreducible g → g∣f → g.natDegree=k) :
    ∃ (ticks : ℕ) (sample : (Fin p.natDegree → F) → State F × ℕ), 0 < ticks ∧
      continueCountedKernel P ticks (s,n)=(PMF.uniformOfFintype (Fin p.natDegree → F)).map sample ∧
      ∀ a, Sampled f p k n s done tail (sample a) a extra := by
  let w := fieldWidth F
  let W := f.natDegree+1
  let d := p.natDegree
  let q := Fintype.card F
  let R := B f+extent done
  have total : extent done+p.natDegree+extent tail=f.natDegree := by simpa [extent,Nat.add_assoc] using h.agenda.totalDegree
  have freq := h.agenda.width (p:=p) (by simp)
  have bounds := low_scratch h.agenda
  have high : 128*W+W ≤ B f := by dsimp [W,B,poolStart];omega
  have reach := select_next_at P sites extra f k s done tail p h sf hk common
  rw [if_neg (by omega)] at reach
  obtain ⟨t0,t,ticks,select,here,ct,noFee⟩ := reach
  have row := (records_append t done (p::tail) _).mp ct.pool
  obtain ⟨n1,u,expand,pu,lu,cu,ch,full,cuAddr,wEq,fee,room,exterior,nats⟩ :=
    expand_run P t expandPC W k q 1 R p sites.expand here ct.live ct.controls ct.cursor
      (ct.agenda.positive _ (by simp)).1 freq (by dsimp [R];omega) row.2.1 row.2.2.1
  have spaceU : u.fieldSpace ≤ cap f+extra := room.trans (max_le ct.space (by dsimp [cap,R];omega))
  have uz : GapZero u W := by
    intro j lo hi
    exact (exterior _ (.inl (by omega))).trans (ct.zeroGap j lo hi)
  have ur : Records u (B f) (done++p::tail) :=
    records_frame t u _ _ ct.pool (fun g hg => (h.agenda.positive g hg).2)
      (fun j hj _ => exterior _ (.inr (by omega)))
      (fun j _ _ => nats _ (by dsimp [tagAddress];omega) (by dsimp [tagAddress];omega))
  have uw : u.naturals binaryWidthReg=w := wEq.trans ct.width
  have ue : Active f k u done (p::tail) prepPC extra :=
    ⟨pu,lu,cu,cuAddr,(nats _ (by decide) (by decide)).trans ct.limit,
      (nats _ (by decide) (by decide)).trans ct.count,uw,h.agenda,ur,uz,
      finite_after expand ct.memory,spaceU⟩
  obtain ⟨v,prep,mem⟩ := prepare_run P prepPC W k q 0 1 w u p sites.prep pu lu cu uw ch full uz
  have before := select.trans (expand.trans prep)
  let sample (a : Fin d → F) := (drawnWindow v drawPC trialPC (d+1) a,n+d)
  have law := drawWindowCode_law P v drawPC trialPC (d+1) d n mem.pc mem.running mem.drawBase mem.drawZero mem.drawLimit
    (fun j hj => sites.draw j hj)
  have all := before.counted n
  refine ⟨(t0+(n1+preparationTicks d))+(4*d+3),sample,by omega,?_,?_⟩
  · rw [continuation_add,all,PMF.pure_bind,←advance_pure_eq_continuation];exact law
  intro a
  let z := (sample a).1
  obtain ⟨inside,outside⟩ := drawnWindow_cells v drawPC trialPC (d+1) a
  obtain ⟨pcZ,live,ops,space,reg⟩ := drawnWindow_controls v drawPC trialPC (d+1) a
  have kept (i : ℕ) (hr : 132 ≤ i) (x : i≠moveSrc) (y : i≠moveDst) (a : i≠moveCount) :
      z.naturals i=u.naturals i :=
    (reg _ (by omega) (by omega)).trans (mem.regs i hr x y a)
  have fields (j : ℕ) (hj : 12*d+4 ≤ j) : z.fields j=u.fields j :=
    (outside _ (.inr (by omega))).trans (mem.external j hj)
  have msp := mem.space
  rw [cu.done] at msp
  have tempCap : v.fieldSpace ≤ cap f+extra := msp.trans (max_le spaceU (max_le (by dsimp [poolAddress,cap,B,poolStart,W];omega)
    (by dsimp [cap,B,poolStart,W];omega)))
  have zcap : z.fieldSpace ≤ cap f+extra := by
    rw [space];unfold drawWindowPeak
    split
    · exact tempCap
    · exact max_le tempCap (by dsimp [cap,B,poolStart,W,d] at *;omega)
  have finite := finite_after before h.memory
  have zm : FiniteMemory z := by
    apply FiniteMemory.countedAdvance P (4*d+3) (p:=PMF.pure (v,n))
    · intro y hy
      simp only [PMF.support_pure,Set.mem_singleton_iff] at hy
      exact hy.symm ▸ finite
    · rw [law,PMF.support_map];exact ⟨a,by simp,rfl⟩
  have zz : Active f k z done (p::tail) trialPC extra :=
    transport ue pcZ (live.trans mem.running) (by
      intro i hi
      simp only [protectedRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact kept _ (by decide) (by decide) (by decide) (by decide))
      (fun j => kept _ (by dsimp [tagAddress];omega) (by dsimp [tagAddress,moveSrc];omega)
        (by dsimp [tagAddress,moveDst];omega) (by dsimp [tagAddress,moveCount];omega))
      (fun j hj => fields j (by dsimp [d] at *;omega)) zm zcap
  refine ⟨pcZ,zz,rfl,ops.trans (mem.charge.trans (fee.trans noFee)),
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans ch.width,
    mem.ports.congr ?_,⟨?_,?_,?_,?_⟩,(reg _ (by decide) (by decide)).trans mem.traceCount⟩
  · intro r hr
    exact reg r (by simp at hr;omega) (by simp at hr;omega)
  · intro i hi
    exact (outside i (.inl hi)).trans (mem.coefficients i hi)
  · intro i hi
    exact (inside ⟨i,hi⟩).trans (coeff_sample d a i hi).symm
  · intro i hi
    rw [outside _ (.inr (by omega)),mem.cleared _ (by omega) (by omega),coeff_zero]
  · intro i hi
    rw [outside _ (.inr (by omega)),mem.cleared _ (by omega) (by omega)]

theorem draw_round (odd : Bool) (f p : F[X]) (k n : ℕ) (s : State F) (done tail : List F[X])
    (h : Active f k s done (p::tail)) (large : k < p.natDegree) (sf : Squarefree f) (hk : 0 < k)
    (common : ∀ g : F[X], Irreducible g → g∣f → g.natDegree=k) :
    ∃ (ticks : ℕ) (sample : (Fin p.natDegree → F) → State F × ℕ), 0 < ticks ∧
      continueCountedKernel (tape odd) ticks (s,n)=(PMF.uniformOfFintype (Fin p.natDegree → F)).map sample ∧
      ∀ a, Sampled f p k n s done tail (sample a) a :=
  draw_round_at (tape odd) (sites odd).agenda 0 f p k n s done tail h large sf hk common

end ANTLocal.Ch20.CompactFactor
end
