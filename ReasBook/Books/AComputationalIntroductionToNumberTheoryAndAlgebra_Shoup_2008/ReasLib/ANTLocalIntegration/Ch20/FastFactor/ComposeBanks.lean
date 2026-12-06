/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BabyTable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.HornerLoop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B2Machine

def bankPorts (fromReg toReg : ℕ) : List NatCommand :=
  [.copy moveSrc fromReg, .copy moveDst toReg, .copy moveCount 17]

def bankCopyCode (e fromReg toReg : ℕ) : Program :=
  controlCode (bankPorts fromReg toReg) ++ deterministic (moveCode (e+3))

/-- Copy one degree-width bank using base addresses held in persistent registers. -/
theorem bank_copy {F : Type*} [Field F] (P : Program) (e fromReg toReg src dst d : ℕ)
    (s : State F) (loc : Placed P e (bankCopyCode e fromReg toReg))
    (pc : s.pc = e) (live : s.status = .running)
    (srcAt : s.naturals fromReg = src) (dstAt : s.naturals toReg = dst)
    (unmodified : toReg ≠ moveSrc) (width : s.naturals 17 = d)
    (zero : s.naturals ctlZero = 0) (one : s.naturals ctlOne = 1)
    (apart : src+d ≤ dst ∨ dst+d ≤ src) :
    ∃ z, DetPath P s z (3 + (6*d+1)) ∧ z.pc = e+9 ∧ z.status = .running ∧
      moveFrame s z ∧ (∀ i < d, z.fields (dst+i) = s.fields (src+i)) ∧
      (∀ i, i < dst ∨ dst+d ≤ i → z.fields i = s.fields i) ∧
      z.fieldOps = s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (max (src+d) (dst+d)) := by
  obtain ⟨ports, copy⟩ := placed_append loc
  let u := controlState (bankPorts fromReg toReg) s
  have front : DetPath P s u 3 := control_run P e _ s ports pc live
  have ready : MoveAt u (e+3) src dst d := by
    constructor <;> simp [u, bankPorts, NatCommand.copy, controlState, NatCommand.apply,
      NatCommand.effect, Function.update_of_ne, unmodified, srcAt, dstAt, width, zero, one, pc,
      live, Nat.add_assoc]
  obtain ⟨z, step, done_, regs, fee, room, data, frame⟩ :=
    move_run P (e+3) src dst d u copy ready apart
  refine ⟨z, front.trans step, by simpa only [Nat.add_assoc, Nat.reduceAdd] using done_.pc,
    done_.running, ?_, data, frame, fee, room⟩
  intro i a b c
  rw [regs i a b c]
  simp [u, bankPorts, controlState, NatCommand.copy, NatCommand.apply,
    NatCommand.effect, Function.update_of_ne, a,b,c]

abbrev hornerTemp := 724

def openHornerPorts : List NatCommand :=
  [.copy vectorPtr 18, .copy degreeReg 17, .copy scalarTempReg hornerTemp]

def composeBridge (e : ℕ) : Program :=
  bankCopyCode e 18 21 ++ (bankCopyCode (e+9) 93 18 ++ controlCode openHornerPorts)

structure ComposeArgs {F : Type*} (s : State F) (src coef temp h n : ℕ) : Prop where
  source : s.naturals hornerTable = src
  coeff : s.naturals hornerCoeffs = coef
  scratch : s.naturals hornerTemp = temp
  width : s.naturals hornerWidth = h
  left : s.naturals hornerLeft = n

theorem ComposeArgs.keep {F : Type*} {s z : State F} {src coef temp h n : ℕ}
    (args : ComposeArgs s src coef temp h n) (keep : ∀ i, 711 < i → z.naturals i = s.naturals i) :
    ComposeArgs z src coef temp h n := by
  constructor
  all_goals rw [keep _ (by decide)]
  all_goals first | exact args.source | exact args.coeff | exact args.scratch |
    exact args.width | exact args.left

/-- Transfer the generated giant power to the multiplier and initialize the accumulator
from the existing zero bank. Coefficient and baby tables survive both transfers. -/
theorem compose_bridge_run_framed {F : Type*} [Field F] (P : Program) (e slot src coef temp h n : ℕ)
    (s : State F) (f b giant : F[X]) (loc : Placed P e (composeBridge e))
    (st : BabyAt s e slot 0 f b giant) (args : ComposeArgs s src coef temp h n) :
    ∃ ticks z, DetPath P s z ticks ∧ HornerAt z (e+21) src coef temp h n f giant 0 ∧
      (∀ i, 9*f.natDegree+3 ≤ i → z.fields i = s.fields i) ∧
      (∀ i, 753 < i → z.naturals i = s.naturals i) ∧ z.fieldOps = s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (9*f.natDegree+3) := by
  let d := f.natDegree
  obtain ⟨a, rest⟩ := placed_append loc
  obtain ⟨bLoc, init⟩ := placed_append rest
  obtain ⟨u, gu, upc, ulive, ur, ugu, uf, ufee, uspace⟩ :=
    bank_copy P e 18 21 (3*d+1) (d+1) d s a st.pc st.go st.cfg.accumulator
      st.cfg.generator (by decide) st.cfg.width st.zero st.one (.inr (by omega))
  have atU (i) (h₁ : i≠moveSrc) (h₂ : i≠moveDst) (h₃ : i≠moveCount) :
      u.naturals i = s.naturals i := ur i h₁ h₂ h₃
  obtain ⟨v, uv, vpc, vlive, vr, vzero, vf, vfee, vspace⟩ :=
    bank_copy P (e+9) 93 18 (6*d+1) (3*d+1) d u bLoc upc ulive
      ((atU _ (by decide) (by decide) (by decide)).trans st.cfg.product)
      ((atU _ (by decide) (by decide) (by decide)).trans st.cfg.accumulator) (by decide)
      ((atU _ (by decide) (by decide) (by decide)).trans st.cfg.width)
      ((atU _ (by decide) (by decide) (by decide)).trans st.zero)
      ((atU _ (by decide) (by decide) (by decide)).trans st.one) (.inr (by omega))
  let z := controlState openHornerPorts v
  have natV (i) (a : i≠moveSrc) (b : i≠moveDst) (c : i≠moveCount) :
      v.naturals i = s.naturals i := (vr i a b c).trans (ur i a b c)
  have vpc' : v.pc = e+18 := vpc.trans (by omega)
  have endPath : DetPath P v z 3 := control_run P (e+18) _ v init vpc' vlive
  have natZ (i) (safe : i ≠ vectorPtr ∧ i ≠ degreeReg ∧ i ≠ scalarTempReg ∧
      i ≠ moveSrc ∧ i ≠ moveDst ∧ i ≠ moveCount) : z.naturals i = s.naturals i := by
    simpa [z,openHornerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,safe.1,safe.2.1,safe.2.2.1] using natV i safe.2.2.2.1 safe.2.2.2.2.1 safe.2.2.2.2.2
  refine ⟨_, z, gu.trans (uv.trans endPath), ?_, ?_, ?_, vfee.trans ufee, ?_⟩
  · refine ⟨?_, vlive, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [z,openHornerPorts,controlState,NatCommand.apply,vpc',Nat.add_assoc]
    · constructor
      all_goals rw [natZ _ (by decide)]
      all_goals first | exact st.cfg.width | exact st.cfg.accumulator | exact st.cfg.work |
        exact st.cfg.scratch | exact st.cfg.generator | exact st.cfg.product
    · exact (natZ _ (by decide)).trans args.source
    · exact (natZ _ (by decide)).trans args.coeff
    · have vz := (natV _ (by decide) (by decide) (by decide)).trans st.zero
      have vt := (natV _ (by decide) (by decide) (by decide)).trans args.scratch
      simp [z,openHornerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,vz,vt]
    · exact (natZ _ (by decide)).trans args.width
    · exact (natZ _ (by decide)).trans args.left
    · have vz := (natV _ (by decide) (by decide) (by decide)).trans st.zero
      have va := (natV _ (by decide) (by decide) (by decide)).trans st.cfg.accumulator
      simp [z,openHornerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,vz,va]
    · have vz := (natV _ (by decide) (by decide) (by decide)).trans st.zero
      have vd := (natV _ (by decide) (by decide) (by decide)).trans st.cfg.width
      simp [z,openHornerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,vz,vd]
    · exact (natZ _ (by decide)).trans st.zero
    · exact (natZ _ (by decide)).trans st.one
    · intro i hi
      change v.fields (3*d+1+i) = (0 : F[X]).coeff i
      rw [vzero i hi, uf _ (.inr (by omega)), st.free i (by dsimp [d] at *; omega)]
      simp
    · intro i hi
      change v.fields (d+1+i) = _
      rw [vf _ (.inl (by omega)), ugu i hi, st.val i hi]
    · intro i hi
      change v.fields i = _
      rw [vf _ (.inl (by dsimp [d] at *; omega)), uf _ (.inl (by dsimp [d] at *; omega)), st.mod_ i hi]
    · intro i hi
      change v.fields (6*d+1+i) = _
      rw [vf _ (.inr (by omega)), uf _ (.inr (by omega)), st.free i hi]
  · intro i hi
    change v.fields i = _
    exact (vf _ (.inr (by dsimp [d] at *; omega))).trans (uf _ (.inr (by dsimp [d] at *; omega)))
  · intro i hi
    apply natZ i; simp only [vectorPtr,degreeReg,scalarTempReg,moveSrc,moveDst,moveCount]; omega
  · change v.fieldSpace ≤ _
    exact vspace.trans (by change u.fieldSpace ≤ max s.fieldSpace (max _ _) at uspace;
                           dsimp [d] at *; omega)

theorem compose_bridge_run {F : Type*} [Field F] (P : Program) (e slot src coef temp h n : ℕ)
    (s : State F) (f b giant : F[X]) (loc : Placed P e (composeBridge e))
    (st : BabyAt s e slot 0 f b giant) (args : ComposeArgs s src coef temp h n) :
    ∃ ticks z, DetPath P s z ticks ∧ HornerAt z (e+21) src coef temp h n f giant 0 ∧
      (∀ i, 9*f.natDegree+3 ≤ i → z.fields i = s.fields i) ∧ z.fieldOps = s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (9*f.natDegree+3) := by
  obtain ⟨n,z,run,atZ,fields,_,ops,space⟩ :=
    compose_bridge_run_framed P e slot src coef temp h n s f b giant loc st args
  exact ⟨n,z,run,atZ,fields,ops,space⟩

end ANTLocal.Ch20.FastFactor
end
