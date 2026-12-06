/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusSeries
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.Machine

abbrev seriesBase := 733
abbrev seriesGap := 734

def switchPorts : List NatCommand :=
  [.mul seriesBase hornerWidth 17, .add seriesBase hornerTable seriesBase,
   .sub seriesGap hornerCoeffs seriesBase, .mul seriesStride hornerWidth hornerWidth,
   .sub seriesGap seriesGap seriesStride, .add hornerTemp hornerCoeffs seriesGap,
   .copy powerSlot hornerTable, .copy powerLeft hornerWidth, .copy hornerLeft hornerWidth]

def seriesSwitchCode (e : ℕ) : Program :=
  bankCopyCode e hornerCoeffs 21 ++ ([det (.fieldConst 18 1)] ++
    ([det (.fieldConst scalarTempReg 0)] ++ controlCode switchPorts))

private theorem constant_step {F : Type*} [Field F] (P : Program) (s : State F)
    (pc reg : ℕ) (k : ℤ) (fetch : P[pc]?=some (det (.fieldConst reg k)))
    (here : s.pc=pc) (go : s.status=.running) :
    DetPath P s (FieldRAM.nextField s (s.naturals reg) (k : F) [] 0) 1 := by
  apply DetPath.one (by simpa only [here] using fetch)
  simp [FieldRAM.step, here, go, det_fetch fetch]

/-- The last baby Frobenius output is both the first giant output and the generator
for the second sweep. Reuse its slot, clear the previous scalar temporary, and keep
every archived row in place. -/
theorem series_switch_run {F : Type*} [Field F] (P : Program) (e src p temp newTemp h : ℕ)
    (f giant b : F[X]) (s : State F) (loc : Placed P e (seriesSwitchCode e))
    (st : HornerAt s e src p temp h h f giant 0)
    (high : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p)
    (out : ∀ j < f.natDegree, s.fields (p+j)=b.coeff j)
    (prev : temp=p+h*h)
    (next : newTemp=p+((p-(src+h*f.natDegree))-(h*h))) :
    ∃ ticks z, DetPath P s z ticks ∧ BabyAt z (e+20) src h f b 1 ∧
      ComposeArgs z src p newTemp h h ∧
      (∀ j, src ≤ j → j ≠ temp → z.fields j=s.fields j) ∧ z.fields temp=0 ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (max (p+f.natDegree) (temp+1)) := by
  let d := f.natDegree
  obtain ⟨copy,rest⟩ := placed_append loc
  obtain ⟨set1,rest⟩ := placed_append rest
  obtain ⟨zero,ports⟩ := placed_append rest
  obtain ⟨u, move, pcU, liveU, nu, values, kept, costU, roomU⟩ :=
    bank_copy P e hornerCoeffs 21 p (d+1) d s copy st.pc st.go st.coeff st.ctrl.generator (by decide)
      st.ctrl.width st.zero st.one (.inr (by dsimp [d] at *; omega))
  have natU (i) (a : i≠moveSrc) (b : i≠moveDst) (c : i≠moveCount) :
      u.naturals i = s.naturals i := nu i a b c
  have accU : u.naturals 18=3*d+1 := (natU _ (by decide) (by decide) (by decide)).trans st.ctrl.accumulator
  have tempU : u.naturals scalarTempReg=temp := (natU _ (by decide) (by decide) (by decide)).trans st.scratch
  let v := FieldRAM.nextField u (3*d+1) (1 : F) [] 0
  have onePath : DetPath P u v 1 := by
    simpa only [accU,Int.cast_one,v] using constant_step P u (e+9) 18 1
      (show P[e+9]?=some (det (.fieldConst 18 1)) from set1 0 (by simp)) pcU liveU
  let a := FieldRAM.nextField v temp (0 : F) [] 0
  have pcV : v.pc=e+10 := by change u.pc+1=_; omega
  have zeroPath : DetPath P v a 1 := by
    have atT : v.naturals scalarTempReg=temp := tempU
    simpa only [atT,Int.cast_zero,a] using constant_step P v (e+10) scalarTempReg 0
      (show P[e+10]?=some (det (.fieldConst scalarTempReg 0)) from zero 0 (by simp)) pcV liveU
  let z := controlState switchPorts a
  have pcA : a.pc=e+11 := by change v.pc+1=_; omega
  have last : DetPath P a z 9 := control_run P _ switchPorts a ports pcA liveU
  have natA (i) (k : i≠moveSrc ∧ i≠moveDst ∧ i≠moveCount) : a.naturals i=s.naturals i :=
    natU i k.1 k.2.1 k.2.2
  have natZ (i) (safe : i≠seriesBase ∧ i≠seriesGap ∧ i≠seriesStride ∧ i≠hornerTemp ∧
      i≠powerSlot ∧ i≠powerLeft ∧ i≠hornerLeft) : z.naturals i=a.naturals i := by
    simp [z,switchPorts,controlState,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      Function.update_of_ne,safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1,safe.2.2.2.2.1,
      safe.2.2.2.2.2.1,safe.2.2.2.2.2.2]
  have az : a.naturals ctlZero=0 := (natA _ (by decide)).trans st.zero
  have aw : a.naturals hornerWidth=h := (natA _ (by decide)).trans st.width
  have atab : a.naturals hornerTable=src := (natA _ (by decide)).trans st.source
  have ac : a.naturals hornerCoeffs=p := (natA _ (by decide)).trans st.coeff
  have ad : a.naturals 17=d := (natA _ (by decide)).trans st.ctrl.width
  have ff (i) (hi : i≠temp) (hi' : i≠3*d+1) : z.fields i = u.fields i := by
    change Function.update (Function.update u.fields (3*d+1) 1) temp 0 i = _
    rw [Function.update_of_ne hi,Function.update_of_ne hi']
  refine ⟨_, z, move.trans (onePath.trans (zeroPath.trans last)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, liveU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [z,switchPorts,controlState,NatCommand.apply,pcA,Nat.add_assoc]
    · constructor
      all_goals rw [natZ _ (by decide),natA _ (by decide)]
      all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
        exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
    · simp [z,switchPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,az,atab]
    · simp [z,switchPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,az,aw]
    · exact (natZ _ (by decide)).trans az
    · exact (natZ _ (by decide)).trans ((natA _ (by decide)).trans st.one)
    · intro j hj
      by_cases j0 : j=0
      · subst j; simp only [Nat.add_zero,Polynomial.coeff_one_zero]
        change Function.update (Function.update u.fields (3*d+1) 1) temp 0 (3*d+1) = _
        rw [Function.update_of_ne (by dsimp [d] at *; omega),Function.update_self]
      · have old := st.acc j hj
        calc
          _ = u.fields (3*d+1+j) := ff _ (by dsimp [d] at *; omega) (by omega)
          _ = s.fields (3*d+1+j) := kept _ (.inr (by omega))
          _ = _ := by simpa [Polynomial.coeff_one,j0] using old
    · intro j hj
      exact (ff _ (by dsimp [d] at *; omega) (by dsimp [d] at *; omega)).trans ((values j hj).trans (out j hj))
    · intro j hj
      exact (ff _ (by dsimp [d] at *; omega) (by dsimp [d] at *; omega)).trans
        ((kept _ (.inl (by dsimp [d] at *; omega))).trans (st.modulus j hj))
    · intro j hj
      exact (ff _ (by dsimp [d] at *; omega) (by dsimp [d] at *; omega)).trans
        ((kept _ (.inr (by omega))).trans (st.clear j hj))
  · refine ⟨(natZ _ (by decide)).trans atab, (natZ _ (by decide)).trans ac, ?_,
      (natZ _ (by decide)).trans aw, ?_⟩
    · simp [z,switchPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
        next,aw,ad,atab,ac,d]
    · simp [z,switchPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,az,aw]
  · intro i hi ne; exact (ff _ ne (by dsimp [d] at *; omega)).trans (kept _ (.inr (by dsimp [d] at *; omega)))
  · change Function.update _ temp 0 temp=0; exact Function.update_self ..
  · change u.fieldOps + 0 + 0 = s.fieldOps; simpa using costU
  · change max (max u.fieldSpace (3*d+1+1)) (temp+1) ≤ _
    exact max_le (max_le (roomU.trans (by dsimp [d] at *; omega)) (by dsimp [d] at *; omega)) (by omega)

end ANTLocal.Ch20.FastFactor
end
