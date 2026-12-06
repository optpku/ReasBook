/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFFiberMean
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFWordLaws
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open AntStatements.Ch15 SEFResidues
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

def pairUnits {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (p:firstGood w n y):UnitPairs n y:=
  firstEquiv valid (firstWordEquiv w n y fit p)
theorem raw_pair_values {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (p:firstGood w n y):
    (pairUnits valid fit p).val.1.val=(p.val.1.val:ZMod n)  ∧  (pairUnits valid fit p).val.2.val=(p.val.2.val:ZMod n):=by
  exact ⟨IsUnit.unit_spec _,IsUnit.unit_spec _⟩

def firstFor {w n y:ℕ} (d:RawShift w n y):firstGood w n y:=⟨(d.property.choose,d.val),d.property.choose_spec⟩
theorem positive_of_sample {G:Type*} [CommGroup G] [Fintype G] (A:Finset G) (a d:G) (h:a^2*d∈A):0<sourceSEFShiftFraction A d:=by
  classical
  unfold sourceSEFShiftFraction;apply div_pos
  · exact_mod_cast Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  · exact_mod_cast Fintype.card_pos

def shiftAsUnit {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n≤2^w) (d:RawShift w n y):
    SourceSEFPositiveShift (sourceSEFSmoothUnits n y):=
  let p:=pairUnits valid fit (firstFor d)
  ⟨p.val.2,positive_of_sample _ _ _ p.property⟩

theorem flat_change {T:Type*} (i j:Fintype T) (u v:Nonempty T):
    @PMF.uniformOfFintype T i u = @PMF.uniformOfFintype T j v:=by
  have eq:i=j:=Subsingleton.elim _ _;cases eq;rfl

theorem shift_val {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (d:RawShift w n y):
    (shiftAsUnit valid fit d).val.val.val=d.val.val:=by
  have cast:=congrArg ZMod.val (raw_pair_values valid fit (firstFor d)).2
  exact cast.trans ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt d.property.choose_spec.2.1))

theorem shift_pair {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (p:firstGood w n y):
    (shiftAsUnit valid fit ((fiberSplit w n y p).1)).val=(pairUnits valid fit p).val.2:=by
  apply Units.ext
  exact (raw_pair_values valid fit (firstFor ((fiberSplit w n y p).1))).2.trans (raw_pair_values valid fit p).2.symm

theorem marginal_law {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w)
    [Fintype (firstGood w n y)] [Nonempty (firstGood w n y)]:
    (PMF.uniformOfFintype (firstGood w n y)).map (fun p=>shiftAsUnit valid fit ((fiberSplit w n y p).1))=
      sourceSEFPositiveDeltaLaw (sourceSEFSmoothUnits n y) (sourceSEFSmoothUnits_nonempty n y valid.1):=by
  let p:=PMF.uniformOfFintype (firstGood w n y)
  have law:p.map (fun x=>(pairUnits valid fit x).val)=sourceSEFFirstRelation _ (sourceSEFSmoothUnits_nonempty n y valid.1):=by
    calc _ = (@PMF.uniformOfFintype (firstWords w n y) (Fintype.ofFinite _) (show Nonempty (firstGood w n y) from inferInstance)).map (fun x=>(pairUnits valid fit x).val) :=
               congrArg (fun t:PMF (firstWords w n y)=>t.map (fun x=>(pairUnits valid fit x).val)) (flat_change _ _ _ _)
         _ = _ := firstWord_law w n y fit valid
  ext d
  change (p.map _) d=(sourceSEFDeltaLaw _ _) d.val
  rw [sourceSEFDeltaLaw,←law,PMF.map_comp,PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro x
  have eq:(d=shiftAsUnit valid fit ((fiberSplit w n y x).1)) ↔ d.val=(pairUnits valid fit x).val.2:=by
    rw [←shift_pair];exact Subtype.ext_iff
  by_cases hit:d.val=(pairUnits valid fit x).val.2 <;> simp only [Function.comp_apply,eq,hit,if_true,if_false]

def rootAsUnit {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (d:RawShift w n y)
    (a:RawFiber w n y d):(ZMod n)ˣ:=(pairUnits valid fit ⟨(a.val,d.val),a.property⟩).val.1

theorem root_val {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (d:RawShift w n y) (a:RawFiber w n y d):
    (rootAsUnit valid fit d a).val.val=a.val.val:=by
  have k:=congrArg ZMod.val (raw_pair_values valid fit (⟨(a.val,d.val),a.property⟩:firstGood w n y)).1
  exact k.trans ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt a.property.1))

theorem root_accepted {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (d:RawShift w n y) (a:RawFiber w n y d):
    (rootAsUnit valid fit d a)^2*(shiftAsUnit valid fit d).val∈sourceSEFSmoothUnits n y:=by
  let p:firstGood w n y:=⟨(a.val,d.val),a.property⟩
  change (pairUnits valid fit p).val.1^2*_∈_
  have h:(shiftAsUnit valid fit d).val=(pairUnits valid fit p).val.2:=shift_pair valid fit p
  rw [h];exact (pairUnits valid fit p).property

theorem conditional_law {w n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (d:RawShift w n y)
    [Fintype (RawFiber w n y d)]:
    (PMF.uniformOfFintype (RawFiber w n y d)).map (rootAsUnit valid fit d)=
      sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) (shiftAsUnit valid fit d):=by
  let D:=shiftAsUnit valid fit d
  have value:D.val.val.val=d.val.val:=shift_val valid fit d
  let e:RawFiber w n y d≃nextWords w n y D.val.val.val:=
    ⟨fun a=>⟨a.val,by change SEFProduct.acceptPair _ D.val.val.val n y;rw [value];exact a.property⟩,fun a=>⟨a.val,by change SEFProduct.acceptPair _ d.val.val n y;rw [←value];exact a.property⟩,fun _=>rfl,fun _=>rfl⟩
  letI : Fintype (nextWords w n y D.val.val.val):=Fintype.ofFinite _
  letI : Nonempty (nextWords w n y D.val.val.val):=e.nonempty_congr.mp inferInstance
  let F:=fun a:nextWords w n y D.val.val.val=>(fixedEquiv valid D.val (nextWordEquiv w n y fit D.val a)).val
  have send:(PMF.uniformOfFintype (RawFiber w n y d)).map e=PMF.uniformOfFintype (nextWords w n y D.val.val.val):=by
    ext z;rw [PMF.map_apply,PMF.uniformOfFintype_apply]
    simp_rw [PMF.uniformOfFintype_apply,show  ∀ x,(z=e x) ↔ e.symm z=x from fun x=>e.symm_apply_eq.symm]
    rw [tsum_ite_eq',Fintype.card_congr e]
  have agree:rootAsUnit valid fit d=F∘e:=by
    funext x;apply Units.ext
    exact (raw_pair_values valid fit (⟨(x.val,d.val),x.property⟩:firstGood w n y)).1.trans (IsUnit.unit_spec _).symm
  rw [agree,←PMF.map_comp,send];exact nextWord_law w n y fit valid D
end ANTLocal.Ch15.SEFCollection
