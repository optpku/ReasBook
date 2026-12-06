/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeriesSwitch
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.Machine

def frobeniusBatchCode (e : ℕ) : Program :=
  frobeniusSeriesCode e ++ (seriesSwitchCode (e+217) ++ frobeniusSeriesCode (e+237))

/-- The last baby power can be reused directly as the seed for giant composition. -/
theorem first_iterate_eq_step {F : Type*} [Field F] [Fintype F] (f b : F[X]) (stride : ℕ)
    (hm : f.Monic) (hd : 0 < f.natDegree) (small : b.natDegree < f.natDegree)
    (known : AdjoinRoot.mk f b=AdjoinRoot.root f ^ (Fintype.card F ^ stride)) :
    composeIterates f b 1=b := by
  obtain ⟨low, image⟩ := composeIterates_spec f b hm stride 1 known
  have eql : AdjoinRoot.mk f (composeIterates f b 1)=AdjoinRoot.mk f b := by simpa [known] using image
  exact ((modByMonic_eq_self_iff hm).mpr low).symm.trans
    ((modByMonic_eq_of_dvd_sub hm (AdjoinRoot.mk_eq_mk.mp eql)).trans
      ((modByMonic_eq_self_iff hm).mpr (degree_lt_degree small)))

/-- The same fixed 454 instructions construct both tables sequentially in one
padded matrix. For m=k+2, its first k+1 required rows are baby outputs. The
next k+1 rows are giant outputs. -/
theorem frobenius_batch_run {F : Type*} [Field F] [Fintype F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h k : ℕ) (f xq : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (qs : xq.natDegree < f.natDegree)
    (image : AdjoinRoot.mk f xq = AdjoinRoot.root f ^ Fintype.card F)
    (loc : Placed P e (frobeniusBatchCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : BabyAt s e src h f xq 1) (args : ComposeArgs s src p temp h h)
    (input : ∀ i < h*h, s.fields (p+i) = ((X : F[X])%ₘf).coeff i)
    (untouched : ∀ j, p+h*h ≤ j → s.fields j=0)
    (hs : 9*f.natDegree+3 ≤ src) (sep : p=src+h*f.natDegree)
    (end1 : temp=p+((k+2)+1)*(h*h)) :
    let w := h*h
    let lastBaby := p+(k+2)*w
    let upper := lastBaby+(k+1)*w
    let stride := composeIterates f xq (k+2)
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             HornerAt z (e+454) src (lastBaby+k*w) upper h h f (advanceBaby f stride 1 h) 0 ∧
             (∀ i < k+1, ∀ j < w, z.fields (p+(i+1)*w+j) = (composeIterates f xq (i+1)).coeff j) ∧
             (∀ i < k+1, ∀ j < w, z.fields (lastBaby+i*w+j) =
               (composeIterates f stride (i+1)).coeff j) ∧
             z.fieldOps = s.fieldOps + 2*(4*f.natDegree*f.natDegree*h) +
               (2*k+2)*(h*(4*f.natDegree*f.natDegree+2*f.natDegree*h)) ∧
             z.fieldSpace ≤ max s.fieldSpace (upper+1) := by
  let w := h*h
  let b0 := (X : F[X])%ₘf
  let raw := RandomFieldRAM.deterministicCode P
  let stride := composeIterates f xq (k+2)
  let lastBaby := p+(k+2)*w
  let upper := lastBaby+(k+1)*w
  obtain ⟨first,rest⟩ := placed_append loc
  obtain ⟨switchLoc,second⟩ := placed_append rest
  have l0 : (frobeniusSeriesCode e).length=217 := rfl
  have l1 : (seriesSwitchCode (e+217)).length=20 := rfl
  have sloc : Placed P (e+217) (seriesSwitchCode (e+217)) := by simpa only [l0] using switchLoc
  have floc : Placed P (e+237) (frobeniusSeriesCode (e+237)) := by
    simpa only [l0,l1,Nat.add_assoc,Nat.reduceAdd] using second
  have positive : 0 < w := hd.trans_le fits
  have unitSmall : b0.natDegree<f.natDegree := natDegree_modByMonic_lt _ hm (fun bad => by simp [bad] at hd)
  have initial (i) : advanceSeries f xq b0 i = composeIterates f xq i := by
    change advanceSeries f xq (composeIterates f xq 0) i = composeIterates f xq i
    simpa only [Nat.zero_add] using advanceSeries_from_iterate f xq 0 i
  obtain ⟨a, firstDone, firstRows, firstKeep, firstFee, firstSpace⟩ :=
    frobenius_series_run P I t e src p temp h (k+2) f xq b0 hm hd fits qs unitSmall first s entry
      st args input (fun j lo _ => untouched j lo) hs sep.ge end1
  let u := FieldRAM.run raw I (t+a)
  have tailEq : temp=lastBaby+w := by
    change temp=p+(k+2+1)*w at end1
    rw [Nat.succ_mul] at end1
    dsimp only [lastBaby]; omega
  have switchEnd : upper=lastBaby+((lastBaby-(src+h*f.natDegree))-w) := by
    dsimp only [upper,lastBaby]; rw [← sep, Nat.add_sub_cancel_left, Nat.succ_mul (k+1)]
    omega
  obtain ⟨b, v, path, secondReady, ports, before, clearTemp, noFee, cap⟩ :=
    series_switch_run P (e+217) src lastBaby temp upper h f (advanceBaby f xq 1 h) stride u sloc firstDone hs
      (by dsimp only [lastBaby]; omega)
      (fun j hj => by have got := firstRows (k+2) le_rfl j (hj.trans_le fits); rwa [initial] at got)
      tailEq switchEnd
  have step := RadicalProduct.advance_path I path (t:=t+a) rfl
  have switchPC : BabyAt v (e+237) src h f stride 1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using secondReady
  have storedBaby (i) (hi : i ≤ k+2) (j) (hj : j<w) :
      v.fields (p+i*w+j)=(composeIterates f xq i).coeff j := by
    have lim := Nat.mul_le_mul_right w hi
    have got := firstRows i hi j hj
    rw [initial] at got
    exact (before _ (by omega) (by dsimp only [lastBaby] at tailEq; omega)).trans got
  have smallStride : stride.natDegree<f.natDegree := by
    change (((composeIterates f xq (k+1)).comp xq)%ₘf).natDegree < _
    exact natDegree_modByMonic_lt _ hm (fun bad => by simp [bad] at hd)
  have powerImage : AdjoinRoot.mk f stride=AdjoinRoot.root f ^ (Fintype.card F ^ (k+2)) := by
    simpa using (composeIterates_spec f xq hm 1 (k+2) (by simpa using image)).2
  have initialGiant (i) : advanceSeries f stride stride i=composeIterates f stride (i+1) := by
    have r := advanceSeries_from_iterate f stride 1 i
    rw [first_iterate_eq_step f stride (k+2) hm hd smallStride powerImage] at r
    simpa only [Nat.add_comm 1 i] using r
  have clean (j) (lo : lastBaby+w≤j) (_ : j<upper) : v.fields j=0 := by
    rcases eq_or_lt_of_le lo with eq | lt
    · simpa only [← eq,← tailEq] using clearTemp
    · have big : temp<j := by omega
      have pRange : p+w≤temp := by dsimp only [lastBaby] at tailEq; omega
      exact (before _ (by omega) (by omega)).trans
        ((firstKeep j (by omega) (.inr big)).trans (untouched j (by omega)))
  obtain ⟨r, finish, giantRows, giantKeep, giantFee, giantSpace⟩ :=
    frobenius_series_run P I ((t+a)+b) (e+237) src lastBaby upper h k f stride stride hm hd fits
      smallStride smallStride floc v step switchPC ports (storedBaby (k+2) le_rfl) clean hs
      (by dsimp only [lastBaby]; omega) rfl
  refine ⟨a+b+r, ?_⟩; dsimp only
  rw [show t+(a+b+r)=t+a+b+r by omega]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show e+454=(e+237)+217 by omega]; exact finish
  · intro i hi j hj
    have lim := Nat.mul_le_mul_right w (show i+1≤k+2 by omega)
    exact (giantKeep _ (by omega) (.inl (by change p+(i+1)*w+j < lastBaby+w; dsimp only [lastBaby]; omega))).trans
      (storedBaby (i+1) (by omega) j hj)
  · intro i hi j hj
    have got := giantRows i (by omega) j hj
    rw [initialGiant] at got; exact got
  · rw [giantFee,noFee]
    change u.fieldOps = _ at firstFee
    rw [firstFee]; ring
  · have lastLe : lastBaby+w≤upper := by dsimp only [upper]; rw [Nat.succ_mul]; omega
    change u.fieldSpace ≤ max s.fieldSpace (temp+1) at firstSpace
    apply giantSpace.trans
    change max v.fieldSpace (upper+1) ≤ max s.fieldSpace (upper+1)
    change f.natDegree≤w at fits
    omega

end ANTLocal.Ch20.FastFactor
end
