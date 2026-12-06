/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeriesRotate
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.Machine

def segmentPairCode (e : ℕ) : Program :=
  babyCode e ++ (composeBridge (e+81) ++ (hornerLoopCode (e+102) ++
    (seriesRotateCode (e+192) ++ (controlCode seriesAdvance ++ hornerLoopCode (e+215)))))

private theorem skip_slot {F : Type*} [Field F] {s : State F} {e src p temp h n : ℕ} {f giant x : F[X]}
    (st : HornerAt s e src p temp h n f giant x) :
    HornerAt (controlState seriesAdvance s) (e+2) src (p+h*h) temp h n f giant x := by
  let z := controlState seriesAdvance s
  have reg (i) (safe : i ≠ seriesStride ∧ i ≠ hornerCoeffs) : z.naturals i=s.naturals i := by
    simp [z,seriesAdvance,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,safe.1,safe.2]
  refine ⟨?_,st.go,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,st.acc,st.gen,st.modulus,st.clear⟩
  · simp [seriesAdvance,controlState,NatCommand.apply,st.pc,Nat.add_assoc]
  · constructor
    all_goals rw [reg _ (by decide)]
    all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
      exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
  · exact (reg _ (by decide)).trans st.source
  · simp [seriesAdvance,controlState,NatCommand.apply,NatCommand.effect,st.coeff,st.width]
  · exact (reg _ (by decide)).trans st.scratch
  · exact (reg _ (by decide)).trans st.width
  · exact (reg _ (by decide)).trans st.left
  · exact (reg _ (by decide)).trans st.outPtr
  · exact (reg _ (by decide)).trans st.deg
  · exact (reg _ (by decide)).trans st.zero
  · exact (reg _ (by decide)).trans st.one

set_option maxRecDepth 8192 in
/-- Compute both modular compositions of a Frobenius-segment merge from two independently
supplied right-hand rows, sharing the baby table and giant multiplier for the left generator.
The first result is archived; the second is returned in the live modular accumulator. -/
theorem segment_pair_run_framed {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h : ℕ) (f b g₁ g₂ : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (bs : b.natDegree < f.natDegree)
    (g₁s : g₁.natDegree < f.natDegree) (g₂s : g₂.natDegree < f.natDegree)
    (loc : Placed P e (segmentPairCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : BabyAt s e src h f b 1) (args : ComposeArgs s src p temp h h)
    (first : ∀ j < h*h, s.fields (p+j)=g₁.coeff j)
    (second : ∀ j < h*h, s.fields (p+2*(h*h)+j)=g₂.coeff j)
    (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p) (room : p+3*(h*h) ≤ temp) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             HornerAt z (e+305) src (p+2*(h*h)) temp h 0 f (advanceBaby f b 1 h) ((g₂.comp b)%ₘf) ∧
             (∀ j < f.natDegree, z.fields (p+h*h+j)=((g₁.comp b)%ₘf).coeff j) ∧
             (∀ i, src+h*f.natDegree ≤ i → (i < p+h*h ∨ p+h*h+f.natDegree ≤ i) →
                i ≠ temp → z.fields i=s.fields i) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i<src → z.fields i=s.fields i) ∧
             (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
             z.fieldOps=s.fieldOps + 4*f.natDegree*f.natDegree*h +
               2*(h*(4*f.natDegree*f.natDegree+2*f.natDegree*h)) ∧
             z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  let d := f.natDegree
  let w := h*h
  let raw := RandomFieldRAM.deterministicCode P
  let powers := advanceBaby f b 1
  let giant := powers h
  change src+h*d ≤ p at sep
  change 9*d+3 ≤ src at hs
  change d ≤ w at fits
  change p+3*w ≤ temp at room
  have small (i) : (powers i).natDegree < d := advanceBaby_small f b 1 i hm hd (by simpa using hd)
  have image (i) : AdjoinRoot.mk f (powers i)=AdjoinRoot.mk f b ^ i := by
    simpa [powers] using advanceBaby_image f b 1 i
  obtain ⟨babies,rest⟩ := placed_append loc
  obtain ⟨bridge,rest⟩ := placed_append rest
  obtain ⟨run1,rest⟩ := placed_append rest
  obtain ⟨rotate,rest⟩ := placed_append rest
  obtain ⟨skip,run2⟩ := placed_append rest
  have l0 : (babyCode e).length=81 := rfl
  have l1 : (composeBridge (e+81)).length=21 := rfl
  have l2 : (hornerLoopCode (e+102)).length=90 := rfl
  have l3 : (seriesRotateCode (e+192)).length=21 := rfl
  have l4 : (controlCode seriesAdvance).length=2 := rfl
  simp only [l0,l1,l2,l3,l4,Nat.add_assoc,Nat.reduceAdd] at bridge run1 rotate skip run2
  obtain ⟨a, ready, table, outside, regs, feeA, spaceA⟩ :=
    baby_table_run P I t e src h f b 1 hm hd bs (by simpa using hd) hs babies (entry ▸ st)
  let u := FieldRAM.run raw I (t+a)
  obtain ⟨c,v,path,initialized,guarded,regsC,feeC,spaceC⟩ :=
    compose_bridge_run_framed P (e+81) (src+h*d) src p temp h h u f b giant bridge ready
      (args.keep (fun i hi => (regs i hi).trans (by rw [entry])))
  have atV := RadicalProduct.advance_path I path (t:=t+a) rfl
  have keepV (i) (hi : src+h*d ≤ i) : v.fields i=s.fields i :=
    (guarded i (by change 9*d+3 ≤ src at hs; omega)).trans
      ((outside i (by change 9*d+3 ≤ i; change 9*d+3 ≤ src at hs; omega) (.inr hi)).trans (by rw [entry]))
  have rowsV (i) (hi : i < h) (j) (hj : j < d) : v.fields (src+i*d+j)=(powers i).coeff j :=
    (guarded _ (by omega)).trans (table i hi j hj)
  have zeroSmall : (0 : F[X]).natDegree < d := by simpa only [Polynomial.natDegree_zero] using hd
  obtain ⟨r, exit₁, keep₁, regs₁, fee₁, space₁⟩ :=
    horner_loop_run_framed P I (t+a+c) (e+102) src p temp h h f g₁ giant 0 powers hm hd (small h) zeroSmall
      (fun i _ => small i) run1 v atV initialized rowsV (fun j hj => (keepV _ (by omega)).trans (first j hj))
      hs (by omega) (by omega) (.inr (by change src+h*d ≤ temp; omega)) (.inr (by omega))
  let x := FieldRAM.run raw I (t+a+c+r)
  have res₁ := descendHorner_composition f g₁ b giant h h powers hm hd (g₁s.trans_le fits)
    (fun i _ => small i) (fun i _ => image i) (image h)
  have done₁ : HornerAt x (e+192) src p temp h 0 f giant ((g₁.comp b)%ₘf) := by
    simpa only [x,raw,Nat.add_assoc,Nat.reduceAdd,res₁] using exit₁
  obtain ⟨k,y,save,restored,value,far,regsR,feeR,spaceR⟩ :=
    series_rotate_framed P (e+192) src p temp h f giant ((g₁.comp b)%ₘf) x rotate done₁ (by omega)
  let y' := controlState seriesAdvance y
  have skipPath : DetPath P y y' 2 := control_run P (e+213) seriesAdvance y skip
    (restored.pc.trans (by omega)) restored.go
  have time := RadicalProduct.advance_path I (save.trans skipPath) (t:=t+a+c+r) rfl
  have restored' : HornerAt y' (e+215) src (p+2*w) temp h h f giant 0 := by
    have a' := skip_slot restored
    simpa only [y',w,two_mul,Nat.add_assoc,Nat.reduceAdd] using a'
  have keepY (i) (hi : 9*d+3 ≤ i) (ne : i ≠ temp) (free : i < p+w ∨ p+w+d ≤ i) :
      y'.fields i=v.fields i := (far i hi free).trans (keep₁ i hi ne)
  have tableY (i) (hi : i < h) (j) (hj : j < d) : y'.fields (src+i*d+j)=(powers i).coeff j := by
    have bound := Nat.mul_le_mul_right d (show i+1 ≤ h by omega)
    rw [Nat.succ_mul] at bound
    exact (keepY _ (by omega) (by omega) (.inl (by change src+h*d ≤ p at sep; omega))).trans (rowsV i hi j hj)
  have other (j) (hj : j < w) : y'.fields (p+2*w+j)=g₂.coeff j := by
    change d ≤ w at fits; change p+3*w ≤ temp at room
    exact (keepY _ (by omega) (by omega) (.inr (by omega))).trans ((keepV _ (by omega)).trans (second j hj))
  obtain ⟨l,exit₂,keep₂,regs₂,fee₂,space₂⟩ :=
    horner_loop_run_framed P I ((t+a+c+r)+(k+2)) (e+215) src (p+2*w) temp h h f g₂ giant 0 powers hm hd
      (small h) zeroSmall (fun i _ => small i) run2 y' time restored' tableY other hs
      (by omega) (by omega) (.inr (by change src+h*d ≤ temp; omega)) (.inr (by change p+3*w ≤ temp at room; omega))
  have res₂ := descendHorner_composition f g₂ b giant h h powers hm hd (g₂s.trans_le fits)
    (fun i _ => small i) (fun i _ => image i) (image h)
  refine ⟨a+c+r+(k+2)+l,?_⟩; dsimp only
  rw [show t+(a+c+r+(k+2)+l)=((t+a+c+r)+(k+2))+l by omega]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [res₂] at exit₂
    rw [show e+305=(e+215)+90 by omega]; exact exit₂
  · intro j hj
    have bnd : f.natDegree ≤ w := fits
    exact (keep₂ _ (by omega) (by change p+3*w ≤ temp at room; change p+w+j ≠ temp; omega)).trans (value j hj)
  · intro i hi free ne
    exact (keep₂ i (by omega) ne).trans ((keepY i (by omega) ne free).trans (keepV i hi))
  · intro i hi below
    change 9*d+3 ≤ i at hi
    exact (keep₂ i hi (by omega)).trans ((keepY i hi (by omega) (.inl (by omega))).trans
      ((guarded i hi).trans ((outside i hi (.inl below)).trans (by rw [entry]))))
  · intro i hi
    have skipKeep : y'.naturals i = y.naturals i := by
      simp [y',seriesAdvance,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
        show i≠hornerCoeffs by change i≠723; omega,show i≠seriesStride by change i≠731; omega]
    exact (regs₂ i hi).trans (skipKeep.trans ((regsR i hi).trans ((regs₁ i hi).trans
      ((regsC i hi).trans ((regs i (by omega)).trans (by rw [entry]))))))
  · rw [fee₂]
    change y.fieldOps + _ = _
    rw [feeR,show x.fieldOps=v.fieldOps+_ from fee₁,feeC]
    rw [entry] at feeA
    change u.fieldOps = _ at feeA; rw [feeA]; ring
  · rw [entry] at spaceA
    change u.fieldSpace ≤ max s.fieldSpace (src+h*d) at spaceA
    change x.fieldSpace ≤ max v.fieldSpace _ at space₁
    change d ≤ w at fits; change p+3*w ≤ temp at room
    apply space₂.trans
    change max y.fieldSpace (max (src+h*d) (max (p+2*w+w) (temp+1))) ≤ _
    dsimp only [d,w] at *
    omega

theorem segment_pair_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h : ℕ) (f b g₁ g₂ : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (bs : b.natDegree < f.natDegree)
    (g₁s : g₁.natDegree < f.natDegree) (g₂s : g₂.natDegree < f.natDegree)
    (loc : Placed P e (segmentPairCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : BabyAt s e src h f b 1) (args : ComposeArgs s src p temp h h)
    (first : ∀ j < h*h, s.fields (p+j)=g₁.coeff j)
    (second : ∀ j < h*h, s.fields (p+2*(h*h)+j)=g₂.coeff j)
    (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p) (room : p+3*(h*h) ≤ temp) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             HornerAt z (e+305) src (p+2*(h*h)) temp h 0 f (advanceBaby f b 1 h) ((g₂.comp b)%ₘf) ∧
             (∀ j < f.natDegree, z.fields (p+h*h+j)=((g₁.comp b)%ₘf).coeff j) ∧
             (∀ i, src+h*f.natDegree ≤ i → (i < p+h*h ∨ p+h*h+f.natDegree ≤ i) →
                i ≠ temp → z.fields i=s.fields i) ∧
             z.fieldOps=s.fieldOps + 4*f.natDegree*f.natDegree*h +
               2*(h*(4*f.natDegree*f.natDegree+2*f.natDegree*h)) ∧
             z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  obtain ⟨n,ready,val,far,_,_,fee,space⟩ := segment_pair_run_framed P I t e src p temp h
    f b g₁ g₂ hm hd fits bs g₁s g₂s loc s entry st args first second hs sep room
  exact ⟨n,ready,val,far,fee,space⟩

end ANTLocal.Ch20.FastFactor
end
