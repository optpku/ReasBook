/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLDrawSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSamplingSafety
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposal
import Mathlib.Tactic

/-! A single finite oracle-free program segment contains the fair sampler,
range gate, and deterministic relation cycle with real return addresses. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM (Memory)
open AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.Ch15.SEDLElim (TableLayout)
open ANTLocal.Ch15.SEDLTrialMachine (PowerInput stop)
open ANTLocal.SmoothRelations
open ANTLocal.RandomIntRAM (deterministicCode)
open SEDLSampler
attribute [local instance] Classical.propDecidable

def cycle (pc done_ : ℕ) (a b c : PowerInput) : ANTLocal.RandomIntRAM.Program :=
  (reload 520 gateRegs).map .deterministic ++ (SEFFairWord.emit (pc+20) ++
    (trialGate (pc+24) (pc+57) pc ++ coldStage (pc+57) pc pc done_ a b c).map .deterministic)

theorem no_oracle_cycle (pc done_ : ℕ) (a b c : PowerInput) : ANTLocal.RandomIntRAM.NoOracle (cycle pc done_ a b c) := by
  intro key left len right mem
  simp [cycle,SEFFairWord.emit] at mem

private theorem project {P : ANTLocal.RandomIntRAM.Program} {pc : ℕ} {xs : ANTLocal.IntRAM.Program}
    (loc : SEFProposal.Located P pc (xs.map .deterministic)) : Placed (deterministicCode P) pc xs := by
  intro i hi
  have hit : P.getD (pc+i) (.deterministic .halt)=.deterministic (xs.getD i .halt) := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some] using loc i (by simpa)
  simp only [List.getD_eq_getElem?_getD,deterministicCode,List.getElem?_map] at hit ⊢
  cases e:P[pc+i]? with
  | none => simp [e] at hit ⊢; exact hit
  | some op => simp only [e,Option.getD_some] at hit; subst op; simp

structure CycleSites (P : ANTLocal.RandomIntRAM.Program) (pc done_ : ℕ) (a b c : PowerInput) : Prop where
  prep : Placed (deterministicCode P) pc (reload 520 gateRegs)
  random_ : SEFFairWord.Located P (pc+20)
  test : Placed (deterministicCode P) (pc+24) (trialGate (pc+24) (pc+57) pc)
  stage_ : Placed (deterministicCode P) (pc+57) (coldStage (pc+57) pc pc done_ a b c)

theorem cycle_sites {P : ANTLocal.RandomIntRAM.Program} {pc endPC : ℕ} {a b c : PowerInput}
    (loc : SEFProposal.Located P pc (cycle pc endPC a b c)) : CycleSites P pc endPC a b c := by
  have s := SEFProposal.splitLocated (xs:=(reload 520 gateRegs).map .deterministic) loc
  have t := SEFProposal.splitLocated (xs:=SEFFairWord.emit (pc+20)) s.2
  have u := placed_append (xs:=trialGate (pc+24) (pc+57) pc) (project t.2)
  exact ⟨project s.1,fun j=>t.1 j.val j.isLt,u.1,u.2⟩

theorem draw_gate_cycle {P : ANTLocal.RandomIntRAM.Program} {pc done_ p q w y H S s v r tab flags count B pq pp pz : ℕ}
    [Fact q.Prime] {γ α : (ZMod p)ˣ} {t : SEDLUnits.Rows y → Trial p q} {template m : Memory} {a b c : PowerInput}
    (st : Collecting w y H S (s+(s+v)) r tab flags count γ α t template m)
    (sites : CycleSites P pc done_ a b c) (no : ANTLocal.RandomIntRAM.NoOracle P)
    (layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B)
    (archive : GateArchive template B H p q S s v pq pp pz)
    (hH : stop w≤H) (afterS : S+(s+(s+v))≤H) (before : H+771≤r) (raw : r≤tab)
    (controlRoom : H+770≤B) (qRange : stop w≤pq ∧ pq+s≤S) (pRange : stop w≤pp ∧ pp+v≤S)
    (zRange : stop w≤pz ∧ pz+v≤S) (safe : StoreBound B m) :
    ∃ z, BoundedPath (deterministicCode P) ⟨pc,m⟩ ⟨pc+20,z⟩ 20 B ∧ ∀ time : ℕ,
      ANTLocal.RandomIntRAM.runSegment P (SEFFairWord.live (pc+20) z time) (4*(s+(s+v))+1)=
        (PMF.uniformOfFintype (Words s v)).map (draw (pc+20) S s v time z) ∧
      (∀ n≤4*(s+(s+v))+1,∀x∈(ANTLocal.RandomIntRAM.runSegment P (SEFFairWord.live (pc+20) z time) n).support,
        StoreBound B x.core.memory) ∧
      ∀ x : Words s v, ∃ u,
        BoundedPath (deterministicCode P) ⟨pc+24,(draw (pc+20) S s v time z x).core.memory⟩
          ⟨if InRange p q x then pc+57 else pc,u⟩ (9+14*s+14*v) B ∧
        CRT.BitRAM.NaturalWord u S s x.1.val ∧ CRT.BitRAM.NaturalWord u (S+s) s x.2.1.val ∧
        CRT.BitRAM.NaturalWord u (S+s+s) v x.2.2.val ∧ Collecting w y H S (s+(s+v)) r tab flags count γ α t template u := by
  classical
  obtain ⟨z,path,first,last,ports,ready⟩ := gate_setup_run st layout archive hH afterS before raw controlRoom qRange pRange zRange sites.prep safe
  refine ⟨z,path,?_⟩
  intro time
  have big := ports.big
  have law := triple_law P (pc+20) S s v time z no (by omega) first last sites.random_
  have allSafe := SEFSamplingSafety.sample_bound P (pc+20) S (s+(s+v)) time B z no sites.random_ (by omega) first last ports.room
    (ANT.Ch4.InverseMachine.boundedPath_final path)
  refine ⟨law,allSafe,?_⟩
  intro x
  have mem : draw (pc+20) S s v time z x ∈ (ANTLocal.RandomIntRAM.runSegment P (SEFFairWord.live (pc+20) z time) (4*(s+(s+v))+1)).support := by
    rw [law,PMF.mem_support_map_iff]
    exact ⟨x,by simp,rfl⟩
  obtain ⟨u,ran,uWord,vWord,gWord,fr⟩ := trial_gate_run (deterministicCode P) (pc+24) (pc+57) pc (pc+20) S s v time p q B pq pp pz z x
    ports sites.test (allSafe _ le_rfl _ mem)
  have old := (draw_words (pc+20) S s v time z x (by omega)).2.2.2
  refine ⟨u,ran,uWord,vWord,gWord,ready.unchanged layout raw hH afterS (by omega)
    ((fr 258 (by decide)).trans (old _ (by decide) (.inl (by omega)))) ?_⟩
  intro j hi far
  dsimp [stop] at hi
  exact (fr _ (by omega)).trans (old _ (by omega) far)

end ANTLocal.Ch15.SEDLRowPack
