/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFTraceMean
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRecoveredRows
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open AntStatements.Ch15 AntStatements.Ch15.SEFParityRows
open SEFProduct SEFResidues SEFCheckpoints
open ANTLocal.RandomIntRAM
open ANTLocal.IntRAM (Memory)
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

theorem sampler_valid {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w):Nonempty (firstGood w n y):=by
  exact ((firstWordEquiv w n y fit).trans (firstEquiv valid)).symm.nonempty_congr.mp (nonemptyPair valid)

/-- Every successful data row satisfies the source's smoothness test.
The rejection loops therefore induce precisely the joint accepted trace
law on every observable of the archived shift and roots. -/
theorem collector_observable {P:Program} {pc t n y w B:ℕ} [NeZero n] {ref:Memory} (valid:SourceSEFValid n y)
    (env:Inputs P pc t n y w B) (f:State → ℝ≥0∞) (pr:Progressing P f) (lv: ∀ s:State,s.status=.running → f s=0)
    (g:ℕ → List ℕ → ℝ≥0∞) (exit: ∀ d H,H.length=rowCount y → GoodRows n y d H →  ∀ s,Holding (done pc) t n y w B d H ref s → potential P f s=g d H)
    (s:State) (start:Cursor pc t n y w B 0 [] ref s):
    potential P f s=mean (sourceSEFRelationsLaw ((sourceSEFFactorBase y).card+2) (sourceSEFSmoothUnits n y)
      (sourceSEFSmoothUnits_nonempty n y valid.1)) (fun o=>g o.1.val.val.val (List.ofFn (fun i=>(o.2.1 i).val.val))):=by
  have fit:n ≤ 2^w:=by have:=env.space;omega
  letI : Fintype (firstGood w n y):=Fintype.ofFinite _
  letI : Nonempty (firstGood w n y):=sampler_valid valid fit
  let k:ℕ:=(sourceSEFFactorBase y).card+1
  have len:1+k=rowCount y:=by rw [rowCount_eq];dsimp [k];omega
  let G:=fun x:Fin (2^w)×Fin (2^w)=>if h:x∈firstGood w n y then
    let p:firstGood w n y:=⟨x,h⟩
    alongFiber ((fiberSplit w n y p).1) k ((fiberSplit w n y p).2) g else 0
  have hfirst:=first_law env f pr lv G (ref:=ref) (by
    intro x good z hz
    let d:RawShift w n y:=⟨x.2,x.1,good⟩
    letI : Fintype (fixedGood w n y x.2.val):=Fintype.ofFinite _
    letI : Nonempty (fixedGood w n y x.2.val):=⟨⟨x.1,good⟩⟩
    have gh:GoodRows n y x.2.val [x.1.val]:=by intro a ha;obtain rfl := List.mem_singleton.mp ha;exact good
    have fk:k≠0:=by dsimp [k];omega
    have seen:=valid_fixed_law env x.2.isLt f pr lv (g x.2.val) (exit x.2.val) k [x.1.val] len gh z (by simpa [fk] using hz)
    rw [seen,remaining_iid]
    simp only [G,dif_pos good,alongFiber,List.singleton_append]
    rfl) s start
  rw [hfirst]
  calc
    _=mean (PMF.uniformOfFintype (firstGood w n y)) (fun p=>alongFiber ((fiberSplit w n y p).1) k ((fiberSplit w n y p).2) g):=by
      congr 1;funext p;simp only [G,dif_pos p.property]
    _=_:=collector_trace_mean valid fit k g

/-- Instantiating the observable with the actual extractor gives the
complete book distribution, even when different legal dependencies exist. -/
theorem output_observable {P:Program} {pc t n y w B:ℕ} [NeZero n] {ref:Memory} (valid:SourceSEFValid n y)
    (env:Inputs P pc t n y w B) (f:State → ℝ≥0∞) (pr:Progressing P f) (lv: ∀ s:State,s.status=.running → f s=0)
    (pay:ℤ → ℝ≥0∞) (exit: ∀ d H,H.length=rowCount y → GoodRows n y d H →  ∀ s,Holding (done pc) t n y w B d H ref s →
      potential P f s=pay (rawOutput valid d H)) (s:State) (start:Cursor pc t n y w B 0 [] ref s):
    potential P f s=mean (sourceSEFOutputLaw n y valid) pay:=by
  rw [collector_observable valid env f pr lv _ exit s start,←machineKernel_outputLaw n y valid,mean_map]
  congr 1;funext o;rw [output_on_units]
end ANTLocal.Ch15.SEFCollection
