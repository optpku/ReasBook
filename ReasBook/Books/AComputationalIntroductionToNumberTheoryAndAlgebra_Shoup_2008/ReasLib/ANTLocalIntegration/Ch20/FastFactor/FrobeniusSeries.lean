/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeriesLoop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.Machine

def frobeniusSeriesCode (e : ℕ) : Program :=
  babyCode e ++ (composeBridge (e+81) ++ seriesLoopCode (e+102))

/-- Generate a complete sequence of powers from the input polynomial b. The baby table
for modular composition is computed once and shared by every step of the series. -/
theorem frobenius_series_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h count : ℕ) (f b x : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (bs : b.natDegree < f.natDegree) (xs : x.natDegree < f.natDegree)
    (loc : Placed P e (frobeniusSeriesCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : BabyAt s e src h f b 1) (args : ComposeArgs s src p temp h h)
    (input : ∀ i < h*h, s.fields (p+i) = x.coeff i)
    (untouched : ∀ j, p+h*h ≤ j → j < temp → s.fields j=0)
    (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p)
    (stopAddr : temp=p+(count+1)*(h*h)) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             HornerAt z (e+217) src (p+count*(h*h)) temp h h f (advanceBaby f b 1 h) 0 ∧
             (∀ i ≤ count, ∀ j < h*h, z.fields (p+i*(h*h)+j) = (advanceSeries f b x i).coeff j) ∧
             (∀ j, src+h*f.natDegree ≤ j → (j < p+h*h ∨ temp < j) → z.fields j = s.fields j) ∧
             z.fieldOps = s.fieldOps + 4*f.natDegree*f.natDegree*h +
               count*(h*(4*f.natDegree*f.natDegree+2*f.natDegree*h)) ∧
             z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  obtain ⟨init, rest⟩ := placed_append loc
  obtain ⟨bridge, loop⟩ := placed_append rest
  have l0 : (babyCode e).length=81 := rfl
  have l1 : (composeBridge (e+81)).length=21 := rfl
  have br : Placed P (e+81) (composeBridge (e+81)) := by simpa only [l0] using bridge
  have lp : Placed P (e+102) (seriesLoopCode (e+102)) := by
    simpa only [l0,l1,Nat.add_assoc,Nat.reduceAdd] using loop
  let raw := RandomFieldRAM.deterministicCode P
  let powers := advanceBaby f b 1
  let giant := powers h
  have unitSmall : (1 : F[X]).natDegree<f.natDegree := by simpa using hd
  have low (i) : (powers i).natDegree<f.natDegree := advanceBaby_small f b 1 i hm hd unitSmall
  have image (i) : AdjoinRoot.mk f (powers i)=AdjoinRoot.mk f b ^ i := by
    simpa [powers] using advanceBaby_image f b 1 i
  obtain ⟨k, ready, rows, exterior, regs, cost, space⟩ :=
    baby_table_run P I t e src h f b 1 hm hd bs unitSmall hs init (entry ▸ st)
  let u := FieldRAM.run raw I (t+k)
  obtain ⟨a, v, path, prepared, preserve, paid, room⟩ :=
    compose_bridge_run P (e+81) (src+h*f.natDegree) src p temp h h u f b giant br ready
      (args.keep (fun i hi => (regs i hi).trans (by rw [entry])))
  have start := RadicalProduct.advance_path I path (t := t+k) rfl
  have keep (j) (hj : src+h*f.natDegree ≤ j) : v.fields j=s.fields j :=
    (preserve j (by omega)).trans ((exterior j (by omega) (.inr hj)).trans (by rw [entry]))
  obtain ⟨m, stop, allRows, frame, fee, cap⟩ :=
    series_loop_run P I (t+k+a) (e+102) src p temp h count f b giant x powers hm hd fits
      (low h) xs (fun i _ => low i) (fun i _ => image i) (image h) lp v start prepared
      (fun i hi j hj => (preserve _ (by omega)).trans (rows i hi j hj))
      (fun i hi => (keep _ (by omega)).trans (input i hi))
      (fun j lo hi => (keep _ (by omega)).trans (untouched j lo hi)) hs sep stopAddr
  refine ⟨k+a+m, ?_⟩; dsimp only
  rw [show t+(k+a+m)=t+k+a+m by omega]
  refine ⟨?_,allRows,fun j hj span => (frame j (by omega) span).trans (keep j hj),?_,?_⟩
  · change HornerAt _ (e+217) _ _ _ _ _ _ _ _
    rw [show e+217=(e+102)+115 by omega]; exact stop
  · rw [fee,paid]; rw [entry] at cost
    change u.fieldOps=_ at cost; rw [cost]
  · rw [entry] at space; change u.fieldSpace≤_ at space
    rw [Nat.succ_mul] at stopAddr
    exact cap.trans (by omega)

end ANTLocal.Ch20.FastFactor
end
