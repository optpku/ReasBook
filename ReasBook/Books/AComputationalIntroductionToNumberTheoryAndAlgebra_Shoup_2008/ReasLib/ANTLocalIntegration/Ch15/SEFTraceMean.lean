/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFShiftLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFTupleLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open AntStatements.Ch15 SEFResidues SEFCheckpoints
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

def alongFiber {w n y:ℕ} (d:RawShift w n y) (k:ℕ) (first:RawFiber w n y d) (g:ℕ → List ℕ → ℝ≥0∞):ℝ≥0∞:=
  letI : Fintype (RawFiber w n y d):=Fintype.ofFinite _
  iidMean (PMF.uniformOfFintype (RawFiber w n y d)) k (fun xs=>g d.val.val (first.val.val::xs.map (fun a=>a.val.val)))

/-- Integrate out geometric attempt counts. The physical collector
returns exactly the biased first shift and all the accepted source roots. -/
theorem collector_trace_mean {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (k:ℕ)
    [Fintype (firstGood w n y)] [Nonempty (firstGood w n y)] (g:ℕ → List ℕ → ℝ≥0∞):
    mean (PMF.uniformOfFintype (firstGood w n y)) (fun p=>alongFiber ((fiberSplit w n y p).1) k ((fiberSplit w n y p).2) g)=
      mean (sourceSEFRelationsLaw (k+1) (sourceSEFSmoothUnits n y) (sourceSEFSmoothUnits_nonempty n y valid.1))
        (fun o=>g o.1.val.val.val (List.ofFn (fun i=>(o.2.1 i).val.val))):=by
  letI : Fintype (RawShift w n y):=Fintype.ofFinite _
  letI (d:RawShift w n y):Fintype (RawFiber w n y d):=Fintype.ofFinite _
  refine (split_pair (T:=firstGood w n y) (D:=RawShift w n y) (fun d=>↥(RawFiber w n y d)) (fiberSplit w n y) (fun (d:RawShift w n y) (a:RawFiber w n y d)=>alongFiber d k a g)).trans ?_
  unfold sourceSEFRelationsLaw
  rw [mean_bind]
  simp only [mean_bind,mean_map,mean_const]
  let base:=PMF.uniformOfFintype (firstGood w n y)
  change _ = mean (sourceSEFPositiveDeltaLaw _ _) _
  rw [← marginal_law valid fit,mean_map]
  congr 1;funext p
  let d:RawShift w n y:=(fiberSplit w n y p).1
  let D:=shiftAsUnit valid fit d
  let F:=fun (xs:List (ZMod n)ˣ)=>g D.val.val.val (xs.map (fun a=>a.val.val))
  have eq:mean (sourceSEFProductLaw (k+1) (fun _=>sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) D))
      (fun r=>g D.val.val.val (List.ofFn (fun i=>(r i).val.val)))=iidMean (sourceSEFConditionalAlpha _ D) (k+1) F:=by
    simpa only [F,List.map_ofFn,Function.comp_def] using tuple_iid (sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) D) (k+1) F
  rw [eq,←conditional_law valid fit d,iid_map]
  change iidMean (PMF.uniformOfFintype (RawFiber w n y d)) (k+1) (fun xs=>g d.val.val (xs.map (fun a=>a.val.val)))=_
  congr 1;funext xs
  simp [F,D,shift_val,List.map_map,Function.comp_def,root_val]
end ANTLocal.Ch15.SEFCollection
