/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPackedValuation
import Mathlib.Tactic

/-! Convert all scalar valuations of one accepted relation to consecutive
field entries in its augmented matrix row. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM (NaturalWord)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLElim.Control

def advance : List Cmd := [offset 233 233 1,Control.plus 234 243 234,offset 232 232 (-1)]
def columnsCode (pc exit : ℕ) : Program :=
  [.branch .eq (reg 232) (imm 0) exit] ++ (valuationCode (pc+1) ++ (tape advance ++ [jump pc]))

def PackFixed (j : ℕ) := (j<210 ∨ 214<j) ∧ j≠232 ∧ j≠233 ∧ j≠234

theorem columns_run {P : Program} {pc exit w q B : ℕ}
    (loc : Placed P pc (columnsCode pc exit)) (hq : 0<q) (fit : q≤2^(2*w))
    (k r d : ℕ) (v : ℕ → ℕ) (m : Memory) (count : m 232=(k:ℤ))
    (ptr : m 233=(r:ℤ)) (toWord : m 234=(d:ℤ)) (wide : m 243=((2*w:ℕ):ℤ))
    (modulus : m 250=(min (w+1) q:ℕ)) (raw : ∀ j, j<k → m (r+j)=(v j:ℤ))
    (small : ∀ j, j<k → v j≤w) (high : 259≤r ∧ 259≤d)
    (caps : r+k≤B ∧ d+k*(2*w)≤B) (disj : r+k≤d ∨ d+k*(2*w)≤r) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨exit,z⟩ (1+k*(12+8*(2*w))) B ∧
      z 234=((d+k*(2*w):ℕ):ℤ) ∧
      (∀ j, j<k → NaturalWord z (d+j*(2*w)) (2*w) (v j%q)) ∧
      ∀ j, PackFixed j → (j<d ∨ d+k*(2*w)≤j) → z j=m j := by
  have parts := placed_append (xs:=([.branch .eq (reg 232) (imm 0) exit] : Program)) loc
  have mid := placed_append (xs:=valuationCode (pc+1)) parts.2
  have tail := placed_append (xs:=tape advance) mid.2
  induction k generalizing m r d v with
  | zero =>
    have test := branch_path (parts.1 0 (by change 0<1; decide)) (congrArg some count) (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe
    exact ⟨m,by simpa [comparison] using test,by simpa using toWord,fun _ h=>by omega,fun _ _ _=>rfl⟩
  | succ k ih =>
    have test : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
      simpa [comparison,show ¬(k:ℤ)+1=0 by omega] using branch_path (parts.1 0 (by change 0<1; decide)) (congrArg some count) (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe
    simp only [Nat.succ_mul k] at caps disj ⊢
    obtain ⟨a,p,word,fr⟩ := valuation_run m mid.1 ptr (by simpa using raw 0 (by omega)) toWord wide modulus hq
      (small 0 (by omega)) fit high.2 (by omega) (boundedPath_final test)
    have low (j : ℕ) (lo : j<259) (fixed : j<210 ∨ 214<j) : a j=m j := fr j fixed (.inl (by omega))
    have ar := (low 233 (by decide) (.inr (by decide))).trans ptr
    have ad := (low 234 (by decide) (.inr (by decide))).trans toWord
    have aw := (low 243 (by decide) (.inr (by decide))).trans wide
    have ac := (low 232 (by decide) (.inr (by decide))).trans count
    let b := eval advance a
    have fitA : Fits B advance a := by
      simp [advance,Fits,Cmd.apply,Cmd.value,Arg.read,Op.apply,Control.plus,offset,ar,ad,aw,ac]
      omega
    have step := execute P (pc+15) B a advance tail.1 fitA (boundedPath_final p)
    have back := jump_path (tail.2 0 (by change 0<1; decide)) (boundedPath_final step)
    have kept (j : ℕ) (h : j≠233 ∧ j≠234 ∧ j≠232) : b j=a j := by
      apply ANTLocal.Ch15.SEDLElim.Control.frame
      intro c mem
      simp only [advance,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> simp_all [Control.plus,offset]
    have bp : b 233=((r+1:ℕ):ℤ) ∧ b 234=((d+2*w:ℕ):ℤ) ∧ b 232=(k:ℤ) := by
      simp [b,advance,eval,Cmd.apply,Cmd.value,Arg.read,Op.apply,Control.plus,offset,ar,ad,aw,ac]
    have remain (j : ℕ) (hj : j<k) : b (r+1+j)=(v (j+1):ℤ) := by
      rw [kept _ (by omega), fr _ (.inr (by omega)) (by omega),show r+1+j=r+(j+1) by omega]
      exact raw (j+1) (by omega)
    obtain ⟨z,next,out,more,keep⟩ := ih (r+1) (d+2*w) (fun j=>v (j+1)) b bp.2.2 bp.1 bp.2.1
      ((kept 243 (by decide)).trans aw) ((kept 250 (by decide)).trans ((low 250 (by decide) (.inr (by decide))).trans modulus))
      remain (fun j hj=>small _ (by omega)) (by omega) (by omega) (by omega) (boundedPath_final back)
    have joined := boundedPath_trans test (boundedPath_trans p (boundedPath_trans step (boundedPath_trans back next)))
    refine ⟨z,boundedPath_mono joined (by change 1+(7+8*(2*w)+(3+(1+(1+k*(12+8*(2*w))))))≤_; omega),?_,?_,?_⟩
    · convert out using 1
      push_cast
      ring
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        exact word.transport (fun t ht => (keep _ (by unfold PackFixed; omega) (.inl (by omega))).trans (kept _ (by omega)))
      | succ j =>
        simpa only [Nat.succ_mul j,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using more j (by omega)
    · intro j fixed far
      exact (keep j fixed (by omega)).trans ((kept j (by unfold PackFixed at fixed; omega)).trans (fr j fixed.1 (by omega)))

end ANTLocal.Ch15.SEDLRowPack
