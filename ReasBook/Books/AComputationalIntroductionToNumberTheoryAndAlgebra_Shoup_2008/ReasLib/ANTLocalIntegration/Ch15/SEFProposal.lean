/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFFairWord
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFTrialReturn
import Mathlib.Tactic

/-! Each proposal writes either one fresh root or an independent root and
shift into the persistent operand banks.  Both options operate directly
on the same bit arrays consumed by the smoothness trial. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFProposal
open ANTLocal
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM (runSegment NoOracle)
open SEFFairWord (live emit draw_law)
open SEFProduct (bank binaryStop)
open CRT.BitRAM (NaturalWord)

def setup (r : ℕ) : RandomIntRAM.Program := [
  .deterministic (.arithmetic .add (.direct r) (.constant 0) (.direct 0)),
  .deterministic (.arithmetic .add (.direct 0) (.direct 196) (.direct 1))]

def bankCode (pc r : ℕ) := setup r ++ emit (pc+2)
def pairCode (pc : ℕ) := bankCode pc 190 ++ bankCode (pc+6) 191

def Located (P : RandomIntRAM.Program) (pc : ℕ) (xs : RandomIntRAM.Program) :=
  ∀ i<xs.length, P.getD (pc+i) (.deterministic .halt)=xs.getD i (.deterministic .halt)

theorem splitLocated {P xs ys : RandomIntRAM.Program} {pc : ℕ} (h : Located P pc (xs++ys)) :
    Located P pc xs ∧ Located P (pc+xs.length) ys := by
  constructor
  · intro i hi
    have atI := h i (by simp;omega)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi] using atI
  · intro i hi
    have atI := h (xs.length+i) (by simp;omega)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,Nat.add_assoc] using atI

theorem segments (P : RandomIntRAM.Program) (s : RandomIntRAM.State) (k l : ℕ) :
    runSegment P s (k+l)=(runSegment P s k).bind (fun mid => runSegment P mid l) := by
  induction l with
  | zero => simp [runSegment]
  | succ l ih => rw [Nat.add_succ,runSegment,ih,PMF.bind_bind];rfl

private theorem projection {P : RandomIntRAM.Program} {pc : ℕ} {op : IntRAM.Instruction}
    (i : P.getD pc (.deterministic .halt)=.deterministic op) :
    (RandomIntRAM.deterministicCode P).getD pc .halt=op := by
  simp only [RandomIntRAM.deterministicCode,List.getD_eq_getElem?_getD,List.getElem?_map] at *
  cases u : P[pc]? with
  | none => simpa [u] using i
  | some ins => simp only [u,Option.getD_some] at i;subst ins;simp

def prepared (a w : ℕ) (m : Memory) := Function.update (Function.update m 0 (a:ℤ)) 1 ((a+w:ℕ):ℤ)
def sample (pc a w t : ℕ) (m : Memory) (v : Fin (2^w)) :=
  SEFFairWord.result (pc+2) a w (t+2) (prepared a w m) v

theorem bank_law (P : RandomIntRAM.Program) (pc r a w t : ℕ) (m : Memory)
    (no : NoOracle P) (loc : Located P pc (bankCode pc r)) (base : m r=(a:ℤ))
    (width : m 196=(w:ℤ)) (lo : 2 ≤ a) :
    runSegment P (live pc m t) (4*w+3)=(PMF.uniformOfFintype (Fin (2^w))).map (sample pc a w t m) := by
  obtain ⟨init,draw⟩ := splitLocated (xs:=setup r) loc
  have i0 : P.getD pc (.deterministic .halt)=.deterministic (.arithmetic .add (.direct r) (.constant 0) (.direct 0)) :=
    init 0 (by change 0<2;decide)
  have i1 : P.getD (pc+1) (.deterministic .halt)=.deterministic (.arithmetic .add (.direct 0) (.direct 196) (.direct 1)) :=
    init 1 (by change 1<2;decide)
  let m' := Function.update m 0 (a:ℤ)
  have s0 : RandomIntRAM.step P RandomIntRAM.noOracles (live pc m t)=PMF.pure (live (pc+1) m' (t+1)) := by
    simp only [RandomIntRAM.step,live,ne_eq,not_true_eq_false,if_false,i0,IntRAM.step,projection i0,IntRAM.read,IntRAM.address,IntRAM.arithmetic,base];simp [m']
  have s1 : RandomIntRAM.step P RandomIntRAM.noOracles (live (pc+1) m' (t+1))=
      PMF.pure (live (pc+2) (prepared a w m) (t+2)) := by
    simp only [RandomIntRAM.step,live,ne_eq,not_true_eq_false,if_false,i1,IntRAM.step,projection i1,IntRAM.read,IntRAM.address,IntRAM.arithmetic];simp [m',width,prepared]
  have setupDone : runSegment P (live pc m t) 2=PMF.pure (live (pc+2) (prepared a w m) (t+2)) := by
    simp only [runSegment,PMF.pure_bind,s0,s1]
  rw [show 4*w+3=2+(4*w+1) by omega,segments,setupDone,PMF.pure_bind]
  exact draw_law P _ a w _ _ no lo (by simp [prepared]) (by simp [prepared])
    (fun i => draw i.val i.isLt)

theorem sample_spec (pc a w t : ℕ) (m : Memory) (v : Fin (2^w)) (lo : 2 ≤ a) :
    NaturalWord (sample pc a w t m v).core.memory a w v.val ∧
      (∀ j, 2 ≤ j → (j<a ∨ a+w ≤ j) → (sample pc a w t m v).core.memory j=m j) ∧
      (sample pc a w t m v).core.memory 0=((a+w:ℕ):ℤ) ∧
      (sample pc a w t m v).core.memory 1=((a+w:ℕ):ℤ) := by
  have ⟨word,frame⟩ := SEFFairWord.result_spec (pc+2) a w (t+2) (prepared a w m) v lo
  refine ⟨word,fun j hj away => (frame j (by omega) away).trans ?_,?_,?_⟩
  · simp [prepared,Function.update_of_ne (by omega : j ≠ 1),Function.update_of_ne (by omega : j ≠ 0)]
  · cases w with
    | zero => simp [sample,SEFFairWord.result,SEFFairWord.live,SEFFairWord.written,prepared]
    | succ w => simp [sample,SEFFairWord.result,SEFFairWord.live,SEFFairWord.written,prepared,Nat.add_assoc]
  · exact (frame 1 (by decide) (.inl (by omega))).trans (Function.update_self ..)

def pairResult (pc w t : ℕ) (m : Memory) (a : Fin (2^w)) :=
  sample (pc+6) (bank w 1) w (t+(4*w+3)) (sample pc (bank w 0) w t m a).core.memory

/-- Exactly two independent uniform w-bit sampling instructions sequences are
executed on a new pair proposal. No assumption on the old bank digits. -/
theorem pair_law (P : RandomIntRAM.Program) (pc w t : ℕ) (m : Memory) (no : NoOracle P)
    (loc : Located P pc (pairCode pc)) (ctrl : SEFProduct.Ports m w) :
    let U := PMF.uniformOfFintype (Fin (2^w))
    runSegment P (live pc m t) (8*w+6)=U.bind (fun a => U.map (pairResult pc w t m a)) := by
  dsimp only
  obtain ⟨first,last⟩ := splitLocated (xs:=bankCode pc 190) loc
  have law := bank_law P pc 190 (bank w 0) w t m no first (ctrl.bankPtr 0 (by decide)) ctrl.width (by dsimp [bank];omega)
  rw [show 8*w+6=(4*w+3)+(4*w+3) by omega,segments,law,PMF.bind_map]
  congr 1
  funext a
  obtain ⟨_,frame,_,_⟩ := sample_spec pc (bank w 0) w t m a (by dsimp [bank];omega)
  have base := (frame 191 (by decide) (.inl (by dsimp [bank];omega))).trans (ctrl.bankPtr 1 (by decide))
  have width := (frame 196 (by decide) (.inl (by dsimp [bank];omega))).trans ctrl.width
  simpa only [Function.comp_apply,pairResult,sample,SEFFairWord.result,live,Nat.add_assoc,show 2+(4*w+1)=4*w+3 by omega] using
    bank_law P (pc+6) 191 (bank w 1) w (t+(4*w+3)) _ no last base width (by dsimp [bank];omega)

end ANTLocal.Ch15.SEFProposal
