/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.HornerStep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.HornerValue
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B1Machine ANTLocal.Ch20.Berlekamp.B2Machine

abbrev hornerLeft := 720
abbrev hornerWidth := 721
abbrev hornerTable := 722
abbrev hornerCoeffs := 723

def hornerPorts : List NatCommand :=
  [.sub hornerLeft hornerLeft ctlOne, .mul drawPtr hornerLeft hornerWidth,
   .add drawPtr hornerCoeffs drawPtr, .copy tablePtr hornerTable, .copy rowsLeft hornerWidth]

def hornerLoopCode (e : ℕ) : Program :=
  [det (.branchNatEq hornerLeft ctlZero (e+90) (e+1))] ++
    (controlCode hornerPorts ++ (hornerStepCode (e+6) ++ [det (.jump e)]))

structure HornerAt {F : Type*} [Field F] (s : State F) (e src coef temp h n : ℕ)
    (f giant x : F[X]) : Prop where
  pc : s.pc = e
  go : s.status = .running
  ctrl : RowControls s f.natDegree
  source : s.naturals hornerTable = src
  coeff : s.naturals hornerCoeffs = coef
  scratch : s.naturals scalarTempReg = temp
  width : s.naturals hornerWidth = h
  left : s.naturals hornerLeft = n
  outPtr : s.naturals vectorPtr = 3*f.natDegree+1
  deg : s.naturals degreeReg = f.natDegree
  zero : s.naturals ctlZero = 0
  one : s.naturals ctlOne = 1
  acc : ∀ k < f.natDegree, s.fields (3*f.natDegree+1+k) = x.coeff k
  gen : ∀ k < f.natDegree, s.fields (f.natDegree+1+k) = giant.coeff k
  modulus : ∀ k < f.natDegree, s.fields k = f.coeff k
  clear : ∀ k < 2*f.natDegree, s.fields (6*f.natDegree+1+k) = 0

private theorem step_len (e : ℕ) : (hornerStepCode e).length = 83 := by
  simp only [hornerStepCode, List.length_append, deterministic, List.length_map, rowMultiplyCode_length]
  rfl

/-- The complete descending block loop, with one fixed instruction stream for all input sizes.
The coefficient vector includes padding through the end of the last block. -/
theorem horner_loop_run_framed {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src coef temp h n : ℕ) (f g giant x : F[X]) (powers : ℕ → F[X])
    (hm : f.Monic) (hd : 0 < f.natDegree) (gx : giant.natDegree < f.natDegree)
    (sx : x.natDegree < f.natDegree) (small : ∀ i < h, (powers i).natDegree < f.natDegree)
    (loc : Placed P e (hornerLoopCode e))
    (s : State F) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : HornerAt s e src coef temp h n f giant x)
    (rows : ∀ i < h, ∀ j < f.natDegree, s.fields (src+i*f.natDegree+j) = (powers i).coeff j)
    (weights : ∀ i < n*h, s.fields (coef+i) = g.coeff i)
    (hs : 9*f.natDegree+3 ≤ src) (hc : 9*f.natDegree+3 ≤ coef) (ht : 9*f.natDegree+3 ≤ temp)
    (tm : temp < src ∨ src+h*f.natDegree ≤ temp) (tc : temp < coef ∨ coef+n*h ≤ temp) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             HornerAt z (e+90) src coef temp h 0 f giant
               (descendHorner f giant (blockPolynomial g powers h) x n) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i ≠ temp → z.fields i = s.fields i) ∧
             (∀ i, 753 < i → z.naturals i = s.naturals i) ∧
             z.fieldOps = s.fieldOps + n*(4*f.natDegree*f.natDegree+2*f.natDegree*h) ∧
             z.fieldSpace ≤ max s.fieldSpace (max (src+h*f.natDegree) (max (coef+n*h) (temp+1))) := by
  let raw := RandomFieldRAM.deterministicCode P
  obtain ⟨gate, rest⟩ := placed_append loc
  obtain ⟨ports, rest⟩ := placed_append rest
  obtain ⟨chunk, last⟩ := placed_append rest
  have controlLoc : Placed P (e+1) (controlCode hornerPorts) := ports
  have chunkLoc : Placed P (e+6) (hornerStepCode (e+6)) := by
    simpa only [List.length_cons, List.length_nil, controlCode, List.length_map, hornerPorts,
      Nat.add_assoc, Nat.reduceAdd] using chunk
  have backLoc : P[e+89]? = some (det (.jump e)) := by
    simpa only [List.length_cons, List.length_nil, controlCode, List.length_map, hornerPorts,
      step_len, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, List.getElem?_cons_zero] using last 0 (by simp)
  have cond : P[e]? = some (det (.branchNatEq hornerLeft ctlZero (e+90) (e+1))) := by
    simpa using gate 0 (by simp)
  induction n generalizing t s x with
  | zero =>
    have br := eq_branch_run P s cond st.pc st.go
    rw [if_pos (st.left.trans st.zero.symm)] at br
    have exit := RadicalProduct.advance_path I br (t := t) entry
    refine ⟨1, ?_⟩
    dsimp only
    rw [exit]
    refine ⟨?_, fun _ _ _ => rfl, fun _ _ => rfl, by simp, le_max_left ..⟩
    exact ⟨rfl, st.go, ⟨st.ctrl.width,st.ctrl.accumulator,st.ctrl.work,st.ctrl.scratch,
      st.ctrl.generator,st.ctrl.product⟩, st.source, st.coeff, st.scratch, st.width,
      st.left, st.outPtr, st.deg, st.zero, st.one, st.acc, st.gen, st.modulus, st.clear⟩
  | succ n ih =>
    have br := eq_branch_run P s cond st.pc st.go
    rw [if_neg (by rw [st.left, st.zero]; omega)] at br
    let a : State F := {s with pc := e+1}
    let u := controlState hornerPorts a
    have controlPath : DetPath P a u 5 := control_run P _ hornerPorts a controlLoc rfl st.go
    have start := RadicalProduct.advance_path I (br.trans controlPath) (t := t) entry
    change FieldRAM.run raw I (t+6) = u at start
    have controlNat (i) (ok : i ≠ hornerLeft ∧ i ≠ drawPtr ∧ i ≠ tablePtr ∧ i ≠ rowsLeft) :
        u.naturals i = s.naturals i := by
      simp [u, a, hornerPorts, controlState, NatCommand.copy, NatCommand.apply, NatCommand.effect,
        Function.update_of_ne, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2]
    have ctrl : RowControls u f.natDegree := by
      constructor
      all_goals rw [controlNat _ (by decide)]
      all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
        exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
    have setup : DotAt u (e+6) src (coef+n*h) (3*f.natDegree+1) temp f.natDegree h := by
      constructor <;> simp [u,a,hornerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
        st.source,st.coeff,st.scratch,st.width,st.left,st.deg,st.outPtr,st.zero,st.one,st.go,Nat.add_assoc]
    have remaining : u.naturals hornerLeft = n := by
      simp [u,a,hornerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,st.left,st.one]
    rw [Nat.succ_mul] at tc weights
    obtain ⟨k, finish, acc, frame, gen, mod_, free, regs, charge, room⟩ :=
      horner_step_run P I (t+6) (e+6) src (coef+n*h) temp f.natDegree h n f g giant x powers
        hm rfl hd gx sx chunkLoc u start setup ctrl st.acc st.gen st.modulus st.clear rows
        (fun i hi => by change s.fields ((coef+n*h)+i) = g.coeff (n*h+i); simpa only [Nat.add_assoc] using weights (n*h+i) (by omega))
        hs (by omega) ht tm (by omega)
    let v := FieldRAM.run raw I ((t+6)+k)
    let w := FieldRAM.run raw I (((t+6)+k)+1)
    have jump := jump_run P v backLoc (by change v.pc = e+89; exact finish.pc.trans (by omega)) finish.go
    have reset : w = {v with pc := e} := RadicalProduct.advance_path I jump rfl
    have r (i) (hi : 14 ≤ i) (safe : ¬dotTouched i) : w.naturals i = u.naturals i := by
      rw [reset]
      exact regs i hi safe
    let y := (x*giant)%ₘf + blockPolynomial g powers h n
    have next : HornerAt w e src coef temp h n f giant y := by
      refine ⟨by rw [reset], by rw [reset]; exact finish.go, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        all_goals rw [r _ (by decide) (by unfold dotTouched; decide), controlNat _ (by decide)]
        all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
          exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
      all_goals first
        | (rw [r _ (by decide) (by unfold dotTouched; decide), controlNat _ (by decide)];
           first | exact st.source | exact st.coeff | exact st.scratch | exact st.width |
             exact st.outPtr | exact st.deg | exact st.zero | exact st.one)
        | (rw [r _ (by decide) (by unfold dotTouched; decide)]; exact remaining)
        | (rw [reset]; first | exact acc | exact gen | exact mod_ | exact free)
    have saved (i) (high : 9*f.natDegree+3 ≤ i) (safe : i ≠ temp) : w.fields i = s.fields i := by
      rw [reset]; exact frame i high safe
    have low := natDegree_modByMonic_lt (x*giant) hm (fun h => by simp [h] at hd)
    have ys : y.natDegree < f.natDegree :=
      (natDegree_add_le ..).trans_lt (max_lt low (digit_small g powers h f.natDegree n hd small))
    have row' (i) (hi : i < h) (j) (hj : j < f.natDegree) :
        w.fields (src+i*f.natDegree+j) = (powers i).coeff j := by
      have lim := Nat.mul_le_mul_right f.natDegree (show i+1 ≤ h by omega)
      rw [Nat.succ_mul] at lim
      exact (saved _ (by omega) (by omega)).trans (rows i hi j hj)
    have weight' (i) (hi : i < n*h) : w.fields (coef+i) = g.coeff i :=
      (saved _ (by omega) (by omega)).trans (weights i (by omega))
    obtain ⟨m, done_, outside, keepRegs, ops, space⟩ := ih ((((t+6)+k)+1)) y ys w rfl next row' weight' (by omega)
    refine ⟨6+k+1+m, ?_⟩
    dsimp only
    rw [Nat.succ_mul n h]
    rw [show t+(6+k+1+m) = t+6+k+1+m by omega]
    refine ⟨done_, fun i high safe => (outside i high safe).trans (saved i high safe), ?_, ?_, ?_⟩
    · intro i hi
      refine (keepRegs i hi).trans ((r i (by omega) ?_).trans (controlNat i ?_))
      · simp only [dotTouched,tablePtr,drawPtr,rowsLeft,rowSource,rowTarget,rowRemaining]; omega
      · simp only [hornerLeft,drawPtr,tablePtr,rowsLeft]; omega
    · rw [ops, reset]
      change v.fieldOps + _ = _
      rw [show v.fieldOps = s.fieldOps + 4*f.natDegree*f.natDegree + 2*f.natDegree*h from charge,
        Nat.succ_mul n]; ac_rfl
    · apply space.trans
      rw [reset]
      change max v.fieldSpace _ ≤ _
      have bound : v.fieldSpace ≤ max s.fieldSpace
        (max (src+h*f.natDegree) (max (coef+n*h+h) (temp+1))) := room
      omega

theorem horner_loop_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src coef temp h n : ℕ) (f g giant x : F[X]) (powers : ℕ → F[X])
    (hm : f.Monic) (hd : 0 < f.natDegree) (gx : giant.natDegree < f.natDegree)
    (sx : x.natDegree < f.natDegree) (small : ∀ i < h, (powers i).natDegree < f.natDegree)
    (loc : Placed P e (hornerLoopCode e))
    (s : State F) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : HornerAt s e src coef temp h n f giant x)
    (rows : ∀ i < h, ∀ j < f.natDegree, s.fields (src+i*f.natDegree+j) = (powers i).coeff j)
    (weights : ∀ i < n*h, s.fields (coef+i) = g.coeff i)
    (hs : 9*f.natDegree+3 ≤ src) (hc : 9*f.natDegree+3 ≤ coef) (ht : 9*f.natDegree+3 ≤ temp)
    (tm : temp < src ∨ src+h*f.natDegree ≤ temp) (tc : temp < coef ∨ coef+n*h ≤ temp) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             HornerAt z (e+90) src coef temp h 0 f giant
               (descendHorner f giant (blockPolynomial g powers h) x n) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i ≠ temp → z.fields i = s.fields i) ∧
             z.fieldOps = s.fieldOps + n*(4*f.natDegree*f.natDegree+2*f.natDegree*h) ∧
             z.fieldSpace ≤ max s.fieldSpace (max (src+h*f.natDegree) (max (coef+n*h) (temp+1))) := by
  obtain ⟨n, atZ, fields, _, ops, space⟩ := horner_loop_run_framed P I t e src coef temp h n
    f g giant x powers hm hd gx sx small loc s entry st rows weights hs hc ht tm tc
  exact ⟨n, atZ, fields, ops, space⟩

end ANTLocal.Ch20.FastFactor
end
