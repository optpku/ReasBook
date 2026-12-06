/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketEntry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketEnvironment
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLExecutable
import Mathlib.Tactic

/-! Start the collector of the fixed finite random program at its actual
first row. The deterministic entrance has a prefix bound even while y is being
decoded. The runtime carries the concrete end-of-matrix readback space. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM SEDLInput SEDLRowPack ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety

def program := executable entryCode

private theorem prime_width (p : ℕ) [Fact p.Prime] : width p=p.size := by
  have hp:=Nat.size_pos.mpr (Fact.out (p:=p.Prime)).pos
  rw [width,ANT.Ch4.AdaptiveDivision.binaryDigits_width,max_eq_right (show 1 ≤ p.size by omega)]

theorem start_runtime {p q y : ℕ} [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (cut : 2 ≤ y) (small : q ≤ p) :
    let xs:=packet p q y γ.val.val α.val.val
    ∃ (rt : Runtime (q:=q) program γ α y) (t : ℕ) (m : Memory),
      rt.w=p.size+1 ∧ t ≤ entryCost p q y γ.val.val α.val.val ∧
      run (RandomIntRAM.deterministicCode program) ⟨0,inputMemory xs⟩ t=some ⟨rt.pc,m⟩ ∧
      (∀ tr, Holding rt tr 0 (SEFFairWord.live rt.pc m t)) ∧
      rt.B ≤ storeCoefficient*((serialize xs).length+t+1)^6 ∧
      ∀j ≤ t,∀u,run (RandomIntRAM.deterministicCode program) ⟨0,inputMemory xs⟩ j=some u →
        StoreBound (storeCoefficient*((serialize xs).length+j+1)^6) u.memory := by
  intro xs
  let l:=layout p q y γ.val.val α.val.val
  let pp:=payloadAddress xs []
  let gp:=payloadAddress xs [p,q,y]
  let ap:=payloadAddress xs [p,q,y,γ.val.val]
  let frame:=wiring entryCode
  obtain ⟨m,z,t,tlim,ran,allocation,cells,store,each,limit⟩:=
    run_entry (RandomIntRAM.deterministicCode program) p q y γ.val.val α.val.val cut small frame.input
  obtain ⟨inventory,empty⟩:=initial_environment γ α m z small allocation cells
  have ps : l.v=p.size := prime_width p
  have qs : l.s=q.size := prime_width q
  have kk : l.k=(primeBase y).card := by simp [l,layout,orderedPrimes]
  let rt : Runtime (q:=q) program γ α y :=
    { B := l.bound y, H := l.H, w := l.w, r := l.r, tab := l.tab, flags := l.flags, S := l.S, T := l.T,
      pp := pp, qp := l.Q, g := gp, a := ap, gl := width γ.val.val, al := width α.val.val, pq := l.Q,
      ppGate := pp, pz := l.zero, pc := entryCode.length, done_ := donePC entryCode.length, template := z,
      env := by rw [←ps,←qs];exact inventory
      sites := frame.sites, no := frame.no, exit := frame.exit, realHalt := frame.halt
      readRoom := fun c=>by
        simpa only [kk] using l.read_room y c.val (by simpa only [kk] using c.isLt) }
  refine ⟨rt,t,z,by change l.v+1=p.size+1;rw [ps],tlim,ran,?_,limit.trans (dynamic_envelope _ _),?_⟩
  · intro tr
    refine ⟨rfl,by simp [SEFFairWord.live],store,?_,fun j hj=>by omega⟩
    change Collecting (q:=q) l.w y l.H l.S (q.size+(q.size+p.size)) l.r l.tab l.flags 0 γ α tr z z
    rw [←qs,←ps];exact empty tr
  · intro j hj u hit i
    exact (each j hj u hit i).trans (dynamic_envelope _ _)

end ANTLocal.Ch15.SEDLPacket
