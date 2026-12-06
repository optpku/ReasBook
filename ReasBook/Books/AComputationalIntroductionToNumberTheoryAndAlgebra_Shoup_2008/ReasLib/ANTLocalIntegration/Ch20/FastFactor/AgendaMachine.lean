/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Tape
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandInput
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Agenda
open ANTLocal.Computation EDFMachine EqualDegreeOutput CantorZassenhaus CompactFactor Berlekamp.B2Machine

abbrev kernelPC := finishPC + (haltCode finishPC).length
abbrev evenPC := kernelPC + 3
abbrev oddPC := evenPC + 1312

def dispatch : Program := deterministic
  [.natConst 790 2,.natMod 791 cardReg 790,.branchNatEq 791 ctlZero evenPC oddPC]

def trialGap : Program := [det (.jump kernelPC)] ++ List.replicate 323 (det (.jump splitPC))

def fastTape (trial : Bool → ℕ → ℕ → Program) : Program :=
  edfBootCode 0 ++ (oddWidthCode 20 ++ (initialPart ++ (selectPart ++ (expansionCode expandPC ++
    (prepareCode prepPC ++ (drawWindowCode drawPC trialPC ++ (trialGap ++ (commitPart ++ (haltCode finishPC ++
      (dispatch ++ (trial false evenPC splitPC ++ trial true oddPC splitPC)))))))))))

structure FastSites (P : Program) (trial : Bool → ℕ → ℕ → Program) : Prop extends AgendaSites P where
  jump : P[trialPC]? = some (det (.jump kernelPC))
  selectMode : Placed P kernelPC dispatch
  even : Placed P evenPC (trial false evenPC splitPC)
  odd_ : Placed P oddPC (trial true oddPC splitPC)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem fast_sites (trial : Bool → ℕ → ℕ → Program) (size : (trial false evenPC splitPC).length=1312) :
    FastSites (fastTape trial) trial := by
  have h : Placed (fastTape trial) 0 (fastTape trial) := fun i _ => by simp
  unfold fastTape at h
  obtain ⟨a,h⟩ := placed_append h
  obtain ⟨b,h⟩ := placed_append h
  obtain ⟨c,h⟩ := placed_append h
  obtain ⟨d,h⟩ := placed_append h
  obtain ⟨e,h⟩ := placed_append h
  obtain ⟨f,h⟩ := placed_append h
  obtain ⟨g,h⟩ := placed_append h
  obtain ⟨j,h⟩ := placed_append h
  obtain ⟨i,h⟩ := placed_append h
  obtain ⟨l,h⟩ := placed_append h
  obtain ⟨s,h⟩ := placed_append h
  obtain ⟨t,u⟩ := placed_append h
  have pre : Placed (fastTape trial) trialPC trialGap := j
  have even : Placed (fastTape trial) evenPC (trial false evenPC splitPC) := t
  change Placed (fastTape trial) (evenPC+(trial false evenPC splitPC).length) _ at u
  rw [size] at u
  exact ⟨⟨a,b,c,d,e,f,g,i,l⟩,pre 0 (by decide),s,even,u⟩

def dispatchState {F : Type*} (s : State F) (q : ℕ) : State F :=
  {FieldRAM.nextNat (FieldRAM.nextNat s 790 2) 791 (q%2) with pc := if q%2=0 then evenPC else oddPC}

set_option maxRecDepth 4096 in
theorem dispatch_run {F : Type*} [Field F] (P : Program) (s : State F) (q : ℕ)
    {trial} (site : FastSites P trial) (pc : s.pc=trialPC) (live : s.status=.running)
    (card : s.naturals cardReg=q) (zero : s.naturals ctlZero=0) :
    DetPath P s (dispatchState s q) 4 := by
  let v := {s with pc:=kernelPC}
  let u := FieldRAM.nextNat v 790 2
  let w := FieldRAM.nextNat u 791 (q%2)
  have a := jump_run P s site.jump pc live
  have f0 : P[kernelPC]?=some (det (.natConst 790 2)) := site.selectMode 0 (by decide)
  have f1 : P[kernelPC+1]?=some (det (.natMod 791 cardReg 790)) := site.selectMode 1 (by decide)
  have f2 : P[kernelPC+2]?=some (det (.branchNatEq 791 ctlZero evenPC oddPC)) := site.selectMode 2 (by decide)
  have b : DetPath P v u 1 := by
    apply DetPath.one (show P[v.pc]?=_ from f0)
    simp [v,u,FieldRAM.step,live,det_fetch f0]
  have c : DetPath P u w 1 := by
    apply DetPath.one (show P[u.pc]?=_ from f1)
    simp [w,u,v,FieldRAM.nextNat,FieldRAM.step,live,det_fetch f1,card,cardReg]
  have d := eq_branch_run P w f2 (rfl : w.pc=kernelPC+2) live
  have val : w.naturals 791=q%2 := by simp [w,FieldRAM.nextNat]
  have z : w.naturals ctlZero=0 := by simpa [w,u,v,FieldRAM.nextNat,ctlZero] using zero
  rw [val,z] at d
  cases h : decide (q%2=0) with
  | false =>
    have ne := of_decide_eq_false h
    rw [if_neg ne] at d
    simpa [dispatchState,ne,w,u,v,FieldRAM.nextNat] using a.trans (b.trans (c.trans d))
  | true =>
    have eq := of_decide_eq_true h
    rw [if_pos eq] at d
    simpa [dispatchState,eq,w,u,v,FieldRAM.nextNat] using a.trans (b.trans (c.trans d))

def oddMode (q : ℕ) : Bool := decide (q%2≠0)

theorem valid_odd_mode (F : Type*) [Field F] [Fintype F] : validMode (oddMode (Fintype.card F)) F := by
  by_cases even : Fintype.card F%2=0
  · simp only [oddMode,even,ne_eq,not_true_eq_false,decide_false,validMode,Bool.false_eq_true,↓reduceIte]
    by_contra other
    have odd := FiniteField.odd_card_of_char_ne_two (F:=F) other
    omega
  · have two : 2≤ringChar F := (CharP.char_is_prime F (ringChar F)).two_le
    have ne : ringChar F≠2 := by
      intro hc
      obtain ⟨pos,pow⟩ := characteristicTwo_width (F:=F) hc
      obtain ⟨w,ew⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [pow,ew,pow_succ,Nat.mul_mod] at even
      simp at even
    simpa [oddMode,even,validMode] using (show 2<ringChar F by omega)
end ANTLocal.Ch20.FastFactor.Agenda
end
