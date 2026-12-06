/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposal
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFResidueGuard
import Mathlib.Tactic

/-! The fair-word generator and relation tester share exact heap geometry:
each sampled operand has a zero high half.  A rejected trial can
immediately start another draw in the same state layout. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BitRAM
open SEFProposal (sample sample_spec)

structure Ready (n y w t f B : ℕ) (m : Memory) : Prop where
  ctrl : Ports m w
  tab  : Table m w B t f y
  nw   : NaturalWord m (bank w 5) w n
  pad  : ∀ j, j<2 → ∀ i, w ≤ i → i<2*w → m (bank w j+i)=0
  heap : BinaryHeap (binaryStop w) m
  safe : StoreBound B m
  room : binaryStop w  ≤  B

theorem ready_sample (n y w t f B pc tm b : ℕ) (m : Memory) (v : Fin (2^w)) (small : b<2)
    (ready : Ready n y w t f B m) :
    let z := (sample pc (bank w b) w tm m v).core.memory
    Ready n y w t f B z ∧ NaturalWord z (bank w b) (2*w) v.val := by
  let z := (sample pc (bank w b) w tm m v).core.memory
  have low : 259  ≤  bank w b := by dsimp [bank];omega
  have high : bank w b+w  ≤  bank w 2 := by interval_cases b <;> dsimp [bank] <;> omega
  have room := ready.room
  have top := ready.tab.aboveT
  obtain ⟨aw,fr,ptr,lim⟩ := sample_spec pc (bank w b) w tm m v (by omega)
  have same (i : ℕ) (lo : 2 ≤ i) (apart : i<259 ∨ bank w 2 ≤ i) : z i=m i := fr i lo (by omega)
  have reg (i : ℕ) (lo : 2 ≤ i) (hi : i<259) := same i lo (.inl hi)
  have cc := ready.ctrl
  have tab := ready.tab
  have ctrl : Ports z w := ⟨fun i hi => (reg _ (by omega) (by omega)).trans (cc.bankPtr i hi),
    (reg _ (by decide) (by decide)).trans cc.width,(reg _ (by decide) (by decide)).trans cc.wide,
    (reg _ (by decide) (by decide)).trans cc.zero,(reg _ (by decide) (by decide)).trans cc.one,(reg _ (by decide) (by decide)).trans cc.seed⟩
  have table : Table z w B t f y := ⟨(reg _ (by decide) (by decide)).trans tab.tablePtr,
    (reg _ (by decide) (by decide)).trans tab.tableEnd,(reg _ (by decide) (by decide)).trans tab.destPtr,
    tab.aboveT,tab.aboveF,tab.tableBound,tab.destBound,tab.apart,tab.primes,
    fun i hi => (same _ (by dsimp [binaryStop] at top;omega) (.inr (by dsimp [bank,binaryStop] at top ⊢;omega))).trans (tab.contents i hi)⟩
  have pad (j : ℕ) (sj : j<2) (i : ℕ) (wi : w ≤ i) (hi : i<2*w) : z (bank w j+i)=0 := by
    apply Eq.trans (fr _ (by dsimp [bank];omega) ?_) (ready.pad j sj i wi hi)
    interval_cases j <;> interval_cases b <;> dsimp [bank] <;> omega
  have bit (i : ℕ) (inside : bank w b ≤ i ∧ i<bank w b+w) : z i=0 ∨ z i=1 := by
    have h:=aw.binary (i-bank w b) (by omega)
    simpa only [Nat.add_sub_of_le inside.1] using h
  refine ⟨⟨ctrl,table,ready.nw.transport (fun i _ => same _ (by dsimp [bank];omega) (.inr (by dsimp [bank];omega))),pad,?_,?_,room⟩,
    aw.pad (by omega) (pad b small)⟩
  · intro i age endAt
    by_cases h : bank w b ≤ i ∧ i<bank w b+w
    · rcases bit i h with zero|one <;> rw [show (sample pc (bank w b) w tm m v).core.memory i=z i from rfl] <;> omega
    · rw [fr i (by omega) (by omega)]
      exact ready.heap i age endAt
  · intro i
    by_cases h : bank w b ≤ i ∧ i<bank w b+w
    · rcases bit i h with zero|one <;> change (z i).natAbs ≤ B <;> first | rw [zero];omega | rw [one];dsimp [binaryStop] at room;omega
    · by_cases a : i=0
      · subst i;rw [ptr];change bank w b+w  ≤  B;dsimp [bank,binaryStop] at high room ⊢;omega
      by_cases c : i=1
      · subst i;rw [lim];change bank w b+w  ≤  B;dsimp [bank,binaryStop] at high room ⊢;omega
      rw [fr i (by omega) (by omega)];exact ready.safe i

/-- The modulus comparison only changes its three temporary cells. -/
theorem Ready.control_frame {n y w t f B : ℕ} {m z : Memory} (s : Ready n y w t f B m)
    (safe : StoreBound B z) (fr : ∀ i, 187 ≤ i → z i=m i) : Ready n y w t f B z := by
  have cc:=s.ctrl
  have tab:=s.tab
  have top:=tab.aboveT
  refine ⟨⟨fun i hi=>(fr _ (by omega)).trans (cc.bankPtr i hi),(fr _ (by decide)).trans cc.width,
    (fr _ (by decide)).trans cc.wide,(fr _ (by decide)).trans cc.zero,(fr _ (by decide)).trans cc.one,
    (fr _ (by decide)).trans cc.seed⟩,⟨(fr _ (by decide)).trans tab.tablePtr,(fr _ (by decide)).trans tab.tableEnd,
    (fr _ (by decide)).trans tab.destPtr,tab.aboveT,tab.aboveF,tab.tableBound,tab.destBound,tab.apart,tab.primes,
    fun i hi=>(fr _ (by dsimp [binaryStop] at top;omega)).trans (tab.contents i hi)⟩,
    s.nw.transport (fun i _=>fr _ (by dsimp [bank];omega)),fun j hj i a b=>(fr _ (by dsimp [bank];omega)).trans (s.pad j hj i a b),
    fun i l h=>by rw [fr _ (by omega)];exact s.heap i l h,safe,s.room⟩

theorem RetryOutput.ready {n y w t f B a d : ℕ} {m z : Memory} (out : RetryOutput n y a d w t f B m z)
    (s : Ready n y w t f B m) (safe : StoreBound B z) : Ready n y w t f B z := by
  have top:=s.tab.aboveF
  refine ⟨out.input,out.table,s.nw.transport ?_,?_,out.heap,safe,s.room⟩
  · intro i hi
    apply out.frame _ (by dsimp [bank];omega) (by dsimp [bank];omega) (.inr (by omega)) (.inl (by dsimp [bank,binaryStop] at top ⊢;omega))
  · intro j hj i a b
    apply Eq.trans (out.frame _ (by dsimp [bank];omega) (by dsimp [bank];omega) ?_ ?_) (s.pad j hj i a b)
    · left;interval_cases j <;> dsimp [bank] <;> omega
    · left;interval_cases j <;> dsimp [bank,binaryStop] at top ⊢ <;> omega

end ANTLocal.Ch15.SEFProduct
