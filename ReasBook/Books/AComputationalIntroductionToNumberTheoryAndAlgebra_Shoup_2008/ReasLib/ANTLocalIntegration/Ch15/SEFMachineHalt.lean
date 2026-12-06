/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCompiled
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal
open AntStatements.Ch15 AntStatements.Ch15.SEFParityRows
open SEFProduct SEFCollection
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly
open scoped ENNReal
theorem tailValue {n:ℕ} [NeZero n] (odd:Odd n) (L R:(ZMod n)ˣ) (square:(L/R)^2=1):
    gcdTailValue n (L.val.val-R.val.val+(R.val.val-L.val.val))=productOutput L R:=by
  have diff:L.val.val-R.val.val+(R.val.val-L.val.val)=wordDistance L.val.val R.val.val:=by rw [distance_select];split <;>omega
  have zero:wordDistance L.val.val R.val.val=0 ↔ L=R:=by
    rw [distance_select,Units.ext_iff,← (ZMod.val_injective n).eq_iff];split <;>omega
  rw [diff,←gcd_output odd L R square,gcdTailValue]
  simp only [Nat.gcd_comm n (wordDistance L.val.val R.val.val)]
  simp only [zero,gcd_whole_iff,or_comm]

structure Pointers (t y w:ℕ) (ref:IntRAM.Memory):Prop where
  matrix : ref 212=(SEFCollection.matrix t y w:ℤ)
  flags : ref 213=(SEFCollection.flags t y w:ℤ)
  ex : ref 214=(exponents t y:ℤ)
  roots : ref 215=(SEFCollection.roots t y:ℤ)
  blank : ∀i<rowCount y,ref (SEFCollection.flags t y w+i)=0

theorem halt_after (entry:IntRAM.Program) {t n y w B d:ℕ} [NeZero n] (valid:SourceSEFValid n y)
    (ref:IntRAM.Memory) (ports:Pointers t y w ref) (cap:flags t y w+rowCount y ≤ B)
    (hw:0<w) (space:2*n ≤ 2^w) (size:n.size+2 ≤ 2*w) (H:List ℕ) (full:H.length=rowCount y) (good:GoodRows n y d H)
    (s:RandomIntRAM.State) (hs:Holding (done entry.length) t n y w B d H ref s):
    ∃z, BoundedPath (RandomIntRAM.deterministicCode (executable entry)) s.core z
      (exitTicks w (natUnit n d) (recovered y H)+10000*(w+1)^2) B ∧
      (executable entry).getD z.pc (.deterministic .halt)=.deterministic .halt ∧ IntRAM.outputMatches z.memory [rawOutput valid d H]:=by
  let D:=natUnit n d
  let r:=recovered (n:=n) y H
  let L:=leftProduct D r (rowSet D r)
  let R:=rightProduct valid D r (rowSet D r)
  let P:=RandomIntRAM.deterministicCode (executable entry)
  let pc:=done entry.length
  have wr:=wire entry
  obtain ⟨dv,row,accepted⟩:=recovered_spec valid H full good
  have regs (i:ℕ) (lo:212 ≤ i) (hi:i < 259):s.core.memory i=ref i:=hs.1.slots _ (.inl ⟨lo,hi⟩)
  obtain ⟨m,path,ready,left,right⟩:=extraction_run valid P pc t w B D r H s.core.memory wr.extract full row (by simpa only [D,dv] using hs.1.history)
    hs.1.ready hs.1.counters ((regs _ (by decide) (by decide)).trans ports.matrix)
    ((regs _ (by decide) (by decide)).trans ports.flags) ((regs _ (by decide) (by decide)).trans ports.ex)
    ((regs _ (by decide) (by decide)).trans ports.roots)
    (fun i hi=>(hs.1.slots _ (.inr (Nat.le_add_right ..))).trans (ports.blank i hi)) cap hw space (by simpa only [D,dv] using hs.2)
  obtain ⟨z,go,halt,out,site⟩:=final_run_sites P (pc+637) n w B L.val.val R.val.val m wr.finish ready L.val.val_lt R.val.val_lt hw size left right
  have equal:s.core=⟨pc,s.core.memory⟩:=by cases e:s.core with | mk addr mem=> have p:=hs.1.address;rw [e] at p; exact by simpa [p,pc] using congrArg (fun a=>IntRAM.State.mk a mem) p
  have square:(L/R)^2=1:=products_square valid D r accepted
  have value:productOutput L R=rawOutput valid d H:=extraction_law valid D r
  refine ⟨z,?_,real_halt_after entry _ (by dsimp [pc] at site;omega) halt,?_⟩
  · rw [equal];exact boundedPath_trans path go
  · rwa [tailValue valid.2.1 L R square,value] at out
end ANTLocal.Ch15.SEFMachine
