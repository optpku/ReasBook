/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open AntStatements.Ch15
open ANTLocal.RandomIntRAM SEFCheckpoints
open ANTLocal.IntRAM (Memory)
open scoped ENNReal
attribute [local instance] Classical.propDecidable

theorem reciprocal {X:Type*} [Fintype X] [Nonempty X] (A:Set X) [Fintype A] (C:ℝ≥0∞):
    C/(1-rejectMass (PMF.uniformOfFintype X) A)=C*(Fintype.card X:ℝ≥0∞)/(Fintype.card A:ℝ≥0∞):=by
  rw [accepted_fraction,div_eq_mul_inv C,ENNReal.inv_div (.inl (by finiteness)) (.inl (by positivity))]
  simp only [div_eq_mul_inv,mul_assoc]

theorem avg_fixed (w n y:ℕ) [Fintype (firstGood w n y)] [Nonempty (firstGood w n y)]:
    mean (PMF.uniformOfFintype (firstGood w n y)) (fun x=>perRow w n y x.val.2.val) ≤
      (phaseCost false w y:ℝ≥0∞)*(2^w)*(2^w)/(Fintype.card (firstGood w n y):ℝ≥0∞):=by
  let F:=fun d:RawShift w n y=>↥(RawFiber w n y d)
  letI : Fintype (RawShift w n y):=Fintype.ofFinite _
  letI (d:RawShift w n y):Fintype (F d):=Fintype.ofFinite _
  let e:=fiberSplit w n y
  let c:ℝ≥0∞:=phaseCost false w y
  have per (x:firstGood w n y): perRow w n y x.val.2.val=(c*2^w)/(Fintype.card (F (e x).1):ℝ≥0∞):=by
    letI : Fintype (fixedGood w n y x.val.2.val):=Fintype.ofFinite _
    rw [perRow,reciprocal]
    simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat];rfl
  have card:Fintype.card (RawShift w n y) ≤ 2^w:=by
    simpa using Fintype.card_le_of_injective (fun d:RawShift w n y=>d.val) Subtype.val_injective
  simp_rw [per]
  rw [split_inverse F e]
  have cb:(Fintype.card (RawShift w n y):ℝ≥0∞) ≤ 2^w:=by exact_mod_cast card
  calc
    _ ≤ (Fintype.card (firstGood w n y):ℝ≥0∞)⁻¹*((2^w)*(c*2^w)):=by gcongr
    _ = _:=by unfold c;rw [div_eq_mul_inv];ac_rfl

theorem collector_time {P:Program} {pc t n y w B:ℕ} [NeZero n] {ref:Memory} (valid:SourceSEFValid n y)
    (env:Inputs P pc t n y w B) [Fintype (firstGood w n y)] (R:ℝ≥0∞)
    (exit:∀d H,H.length=rowCount y→GoodRows n y d H→∀s,Holding (done pc) t n y w B d H ref s→potential P clockValue s≤clockValue s+R)
    (s:State) (start:Cursor pc t n y w B 0 [] ref s):
    potential P clockValue s ≤ clockValue s+
      ((phaseCost true w y:ℝ≥0∞)+(rowCount y-1:ℕ)*(phaseCost false w y:ℝ≥0∞))*
      (2^w)*(2^w)/(Fintype.card (firstGood w n y):ℝ≥0∞)+R:=by
  have fit:n≤2^w:=by have:=env.space;omega
  letI : Nonempty (firstGood w n y):=sampler_valid valid fit
  let k:=rowCount y-1
  have N:1+k=rowCount y:=by dsimp [k,rowCount];omega
  have kn:k≠0:=by dsimp [k,rowCount];omega
  let weight:=fun x:Fin (2^w)×Fin (2^w)=>(k:ℝ≥0∞)*perRow w n y x.2.val+R
  have first:=first_time env weight (ref:=ref) (by
    intro x ok z hz
    have seen:GoodRows n y x.2.val [x.1.val]:=by intro a ha;obtain rfl:=List.mem_singleton.mp ha;exact ok
    have times:=valid_fixed_time env x.2.isLt R (exit x.2.val) k [x.1.val] N seen z (by simpa [kn] using hz)
    simpa only [weight,add_assoc] using times) s start
  rw [reciprocal] at first
  simp only [weight,mean_add,mean_const,mean_scale,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at first
  apply first.trans
  calc
    _ ≤ clockValue s+(phaseCost true w y:ℝ≥0∞)*(2^w*2^w)/_+
      ((k:ℝ≥0∞)*((phaseCost false w y:ℝ≥0∞)*(2^w)*(2^w)/(Fintype.card (firstGood w n y):ℝ≥0∞))+R):=by gcongr;apply avg_fixed
    _ = _:=by simp only [k,div_eq_mul_inv,add_mul];ac_rfl
end ANTLocal.Ch15.SEFCollection
