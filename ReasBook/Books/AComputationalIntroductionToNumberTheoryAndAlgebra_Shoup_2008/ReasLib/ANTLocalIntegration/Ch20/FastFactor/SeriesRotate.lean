/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ComposeMachine
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.Machine

abbrev seriesStride := 731
abbrev seriesNext := 732

def seriesAdvance : List NatCommand :=
  [.mul seriesStride hornerWidth hornerWidth, .add hornerCoeffs hornerCoeffs seriesStride]

def seriesReset : List NatCommand := [.copy hornerLeft hornerWidth]

def seriesRotateCode (e : ℕ) : Program :=
  controlCode seriesAdvance ++ (bankCopyCode (e+2) 18 hornerCoeffs ++
    (bankCopyCode (e+11) 93 18 ++ controlCode seriesReset))

/-- A completed Horner accumulation becomes the next dense input and an archived
Frobenius residue. The original coefficient block remains in place. -/
theorem series_rotate_framed {F : Type*} [Field F] (P : Program) (e src p temp h : ℕ)
    (f giant y : F[X]) (s : State F) (loc : Placed P e (seriesRotateCode e))
    (st : HornerAt s e src p temp h 0 f giant y) (high : 9*f.natDegree+3 ≤ p) :
    ∃ ticks z, DetPath P s z ticks ∧
      HornerAt z (e+21) src (p+h*h) temp h h f giant 0 ∧
      (∀ i < f.natDegree, z.fields (p+h*h+i) = y.coeff i) ∧
      (∀ i, 9*f.natDegree+3 ≤ i → (i < p+h*h ∨ p+h*h+f.natDegree ≤ i) →
        z.fields i = s.fields i) ∧
      (∀ i, 753 < i → z.naturals i = s.naturals i) ∧ z.fieldOps = s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (p+h*h+f.natDegree) := by
  let d := f.natDegree
  obtain ⟨front, rest⟩ := placed_append loc
  obtain ⟨copy, rest⟩ := placed_append rest
  obtain ⟨clear, reset⟩ := placed_append rest
  let u := controlState seriesAdvance s
  have prep : DetPath P s u 2 := control_run P e _ s front st.pc st.go
  have natU (i) (a : i≠seriesStride) (b : i≠hornerCoeffs) : u.naturals i = s.naturals i := by
    simp [u,seriesAdvance,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,a,b]
  have up : u.naturals hornerCoeffs = p+h*h := by
    simp [u,seriesAdvance,controlState,NatCommand.apply,NatCommand.effect,st.width,st.coeff]
  have pcU : u.pc = e+2 := by simp [u,seriesAdvance,controlState,NatCommand.apply,st.pc,Nat.add_assoc]
  obtain ⟨v, move, pcV, liveV, nv, stored, vf, feeV, roomV⟩ :=
    bank_copy P (e+2) 18 hornerCoeffs (3*d+1) (p+h*h) d u copy pcU st.go
      ((natU _ (by decide) (by decide)).trans st.ctrl.accumulator) up (by decide)
      ((natU _ (by decide) (by decide)).trans st.ctrl.width)
      ((natU _ (by decide) (by decide)).trans st.zero)
      ((natU _ (by decide) (by decide)).trans st.one) (.inl (by dsimp [d] at *; omega))
  have natV (i) (a : i≠moveSrc) (b : i≠moveDst) (c : i≠moveCount)
      (d : i≠seriesStride) (g : i≠hornerCoeffs) : v.naturals i = s.naturals i :=
    (nv i a b c).trans (natU i d g)
  have pcV' : v.pc=e+11 := pcV.trans (by omega)
  obtain ⟨w, clean, pcW, liveW, nw, zeros, wf, feeW, roomW⟩ :=
    bank_copy P (e+11) 93 18 (6*d+1) (3*d+1) d v clear pcV' liveV
      ((natV _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.ctrl.product)
      ((natV _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.ctrl.accumulator)
      (by decide)
      ((natV _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.ctrl.width)
      ((natV _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.zero)
      ((natV _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.one)
      (.inr (by omega))
  let z := controlState seriesReset w
  have endPath : DetPath P w z 1 := control_run P (e+20) _ w reset (pcW.trans (by omega)) liveW
  have natZ (i) (h0 : i≠hornerLeft ∧ i≠moveSrc ∧ i≠moveDst ∧ i≠moveCount ∧
      i≠seriesStride ∧ i≠hornerCoeffs) : z.naturals i = s.naturals i := by
    change (Function.update w.naturals hornerLeft _) i = _
    rw [Function.update_of_ne h0.1, nw i h0.2.1 h0.2.2.1 h0.2.2.2.1]
    exact natV i h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
  have pZ : z.naturals hornerCoeffs = p+h*h := by
    change w.naturals hornerCoeffs = _
    exact (nw _ (by decide) (by decide) (by decide)).trans
      ((nv _ (by decide) (by decide) (by decide)).trans up)
  have survivor (i) (a : i < 3*d+1 ∨ 3*d+1+d ≤ i) (b : i < p+h*h ∨ p+h*h+d ≤ i) :
      z.fields i = s.fields i := (wf i a).trans (vf i b)
  refine ⟨_,z,prep.trans (move.trans (clean.trans endPath)),?_,?_,?_,?_,feeW.trans feeV,?_⟩
  · refine ⟨?_, liveW, ?_, ?_, pZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change w.pc+1 = e+21
      omega
    · constructor
      all_goals rw [natZ _ (by decide)]
      all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
        exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
    · exact (natZ _ (by decide)).trans st.source
    · exact (natZ _ (by decide)).trans st.scratch
    · exact (natZ _ (by decide)).trans st.width
    · change w.naturals hornerWidth + w.naturals ctlZero = h
      have wr : w.naturals hornerWidth = h := (natZ _ (by decide)).trans st.width
      have zr : w.naturals ctlZero = 0 := (natZ _ (by decide)).trans st.zero
      rw [wr,zr,Nat.add_zero]
    · exact (natZ _ (by decide)).trans st.outPtr
    · exact (natZ _ (by decide)).trans st.deg
    · exact (natZ _ (by decide)).trans st.zero
    · exact (natZ _ (by decide)).trans st.one
    · intro i hi
      change w.fields (3*d+1+i) = (0 : F[X]).coeff i
      have hh : i < d := hi
      rw [zeros i hh, vf _ (.inl (by dsimp [d] at *; omega))]
      change s.fields (6*f.natDegree+1+i) = _
      rw [st.clear i (by omega)]; simp
    · intro i hi
      exact (survivor _ (.inl (by dsimp [d] at *; omega)) (.inl (by dsimp [d] at *; omega))).trans (st.gen i hi)
    · intro i hi
      exact (survivor _ (.inl (by dsimp [d] at *; omega)) (.inl (by dsimp [d] at *; omega))).trans (st.modulus i hi)
    · intro i hi
      exact (survivor _ (.inr (by dsimp [d] at *; omega)) (.inl (by dsimp [d] at *; omega))).trans (st.clear i hi)
  · intro i hi
    exact (wf _ (.inr (by dsimp [d] at *; omega))).trans ((stored i hi).trans (st.acc i hi))
  · intro i hi span
    exact survivor i (.inr (by dsimp [d] at *; omega)) span
  · intro i hi
    apply natZ i; simp only [hornerLeft,moveSrc,moveDst,moveCount,seriesStride,hornerCoeffs]; omega
  · change w.fieldSpace ≤ _
    change v.fieldSpace ≤ max s.fieldSpace _ at roomV
    exact roomW.trans (by dsimp [d] at *; omega)

theorem series_rotate {F : Type*} [Field F] (P : Program) (e src p temp h : ℕ)
    (f giant y : F[X]) (s : State F) (loc : Placed P e (seriesRotateCode e))
    (st : HornerAt s e src p temp h 0 f giant y) (high : 9*f.natDegree+3 ≤ p) :
    ∃ ticks z, DetPath P s z ticks ∧
      HornerAt z (e+21) src (p+h*h) temp h h f giant 0 ∧
      (∀ i < f.natDegree, z.fields (p+h*h+i) = y.coeff i) ∧
      (∀ i, 9*f.natDegree+3 ≤ i → (i < p+h*h ∨ p+h*h+f.natDegree ≤ i) →
        z.fields i = s.fields i) ∧ z.fieldOps = s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (p+h*h+f.natDegree) := by
  obtain ⟨n,z,run,atZ,value,fields,_,ops,space⟩ :=
    series_rotate_framed P e src p temp h f giant y s loc st high
  exact ⟨n,z,run,atZ,value,fields,ops,space⟩

end ANTLocal.Ch20.FastFactor
end
