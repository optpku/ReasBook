/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPhysicalAttempt
import Mathlib.Tactic

/-! Accept a relation by saving its actual root bits and advancing the
exponent-row, root-array and row-count registers together. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM CRT.BinaryMerge
def rootCopy := stagedTransfer ⟨190,202,196⟩ false
def advance : Block := ⟨3,fun _=>[
  .deterministic (.arithmetic .add (.direct 202) (.direct 196) (.direct 202)),
  .deterministic (.arithmetic .add (.direct 200) (.direct 205) (.direct 200)),
  .deterministic (.arithmetic .add (.direct 204) (.constant 1) (.direct 204))]⟩
def archive := seq rootCopy advance
def stride (y : ℕ) := (primeList y).length+1

theorem archive_run (P : Program) (pc n y w t f B a r j : ℕ) (m : Memory)
    (loc : Occurs P pc archive) (s : Ready n y w t f B m) (root : NaturalWord m (bank w 0) w a)
    (rptr : m 202=(r:ℤ)) (index : m 204=(j:ℤ)) (step : m 205=(stride y:ℤ))
    (above : f+2*stride y ≤ r) (afterTable : t+(primeList y).length ≤ f)
    (cap : r+w ≤ B) (jCap : j+1 ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+12,z⟩ (7+6*w) B ∧ Ready n y w t (f+stride y) B z ∧
      NaturalWord z r w a ∧ z 202=((r+w:ℕ):ℤ) ∧ z 204=((j+1:ℕ):ℤ) ∧ z 205=(stride y:ℤ) ∧
      ∀ i, 188 ≤ i → i≠202 → i≠200 → i≠204 → (i<r ∨ r+w ≤ i) → z i=m i := by
  obtain ⟨copy,tail⟩ := occurs_seq (a:=rootCopy) loc rfl
  have top:=s.tab.aboveF
  have rtop : binaryStop w ≤ r := by omega
  have hroom:=s.room
  obtain ⟨u,move,bits,frame⟩ := stagedTransfer_run P pc (bank w 0) r w B ⟨190,202,196⟩ m false copy
    (by decide) (by decide) (by decide) (s.ctrl.bankPtr 0 (by decide)) rptr s.ctrl.width
    (by dsimp [bank];omega) (by dsimp [binaryStop] at rtop;omega)
    (by dsimp [bank,binaryStop] at hroom ⊢;omega) cap (.inr (by dsimp [bank,binaryStop] at rtop ⊢;omega)) s.safe
  have reg (i : ℕ) (lo : 128 ≤ i) (lower : i<259) := frame i lo (.inl (by dsimp [binaryStop] at rtop;omega))
  have h0 : P.getD (pc+9) .halt=.arithmetic .add (.direct 202) (.direct 196) (.direct 202) := tail ⟨0,by decide⟩
  have h1 : P.getD (pc+10) .halt=.arithmetic .add (.direct 200) (.direct 205) (.direct 200) := tail ⟨1,by decide⟩
  have h2 : P.getD (pc+11) .halt=.arithmetic .add (.direct 204) (.constant 1) (.direct 204) := tail ⟨2,by decide⟩
  let v:=Function.update u 202 ((r+w:ℕ):ℤ)
  let x:=Function.update v 200 ((f+stride y:ℕ):ℤ)
  let z:=Function.update x 204 ((j+1:ℕ):ℤ)
  have add0 : BoundedPath P ⟨pc+9,u⟩ ⟨pc+10,v⟩ 1 B := registerWrite_path h0 (congrArg some ((reg 202 (by decide) (by decide)).trans rptr))
    (congrArg some ((reg 196 (by decide) (by decide)).trans s.ctrl.width)) (by simp [arithmetic]) rfl (boundedPath_final move) cap
  have vfp : v 200=(f:ℤ) := (Function.update_of_ne (by decide : 200≠202) _ _).trans ((reg 200 (by decide) (by decide)).trans s.tab.destPtr)
  have vsp : v 205=(stride y:ℤ) := (Function.update_of_ne (by decide : 205≠202) _ _).trans ((reg 205 (by decide) (by decide)).trans step)
  have add1 : BoundedPath P ⟨pc+10,v⟩ ⟨pc+11,x⟩ 1 B := registerWrite_path h1 (congrArg some vfp) (congrArg some vsp)
    (by simp [arithmetic]) rfl (boundedPath_final add0) (by change f+stride y ≤ B;omega)
  have xj : x 204=(j:ℤ) := by simpa [x,v] using (reg 204 (by decide) (by decide)).trans index
  have add2 : BoundedPath P ⟨pc+11,x⟩ ⟨pc+12,z⟩ 1 B := registerWrite_path h2 (congrArg some xj) (y:=1) rfl
    (by simp [arithmetic]) rfl (boundedPath_final add1) jCap
  have keep (i : ℕ) (lo : 188 ≤ i) (h0 : i≠202) (h1 : i≠200) (h2 : i≠204) (apart : i<r ∨ r+w ≤ i) :
      z i=m i := (Function.update_of_ne h2 _ _).trans ((Function.update_of_ne h1 _ _).trans
        ((Function.update_of_ne h0 _ _).trans (frame i (by omega) apart)))
  have regZ (i : ℕ) (lo : 188 ≤ i) (h0 : i≠202) (h1 : i≠200) (h2 : i≠204) (hi : i<259) := keep i lo h0 h1 h2 (.inl (by dsimp [binaryStop] at rtop;omega))
  have low (i : ℕ) (lo : 259 ≤ i) (h : i<r) : z i=m i := keep i (by omega) (by omega) (by omega) (by omega) (.inl h)
  have cc:=s.ctrl
  have tab:=s.tab
  have tableTop:=tab.aboveT
  have ctl : Ports z w := by
    constructor
    · intro i hi;exact (regZ _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (cc.bankPtr i hi)
    all_goals apply (regZ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    all_goals first |exact cc.width|exact cc.wide|exact cc.zero|exact cc.one|exact cc.seed
  have newF : z 200=((f+stride y:ℕ):ℤ) := by simp [z,x]
  have nextTable : Table z w B t (f+stride y) y := ⟨(regZ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans tab.tablePtr,
    (regZ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans tab.tableEnd,newF,tableTop,by omega,
    tab.tableBound,by dsimp [stride] at above ⊢;omega,.inl (by omega),tab.primes,
    fun i hi=>(low _ (by dsimp [binaryStop] at tableTop;omega) (by omega)).trans (tab.contents i hi)⟩
  have ready : Ready n y w t (f+stride y) B z := ⟨ctl,nextTable,
    s.nw.transport (fun i hi=>low _ (by dsimp [bank];omega) (by dsimp [bank,binaryStop] at rtop ⊢;omega)),
    fun b hb i wi hi=>(low _ (by dsimp [bank];omega) (by interval_cases b <;> dsimp [bank,binaryStop] at rtop ⊢ <;> omega)).trans (s.pad b hb i wi hi),
    fun i lo hi=>by rw [low i lo (by omega)];exact s.heap i lo hi,boundedPath_final add2,s.room⟩
  have stored : NaturalWord z r w a := root.transport (fun i hi=>by
    have el:=bits i hi
    simpa [z,x,v,Function.update_of_ne (show r+i≠204 by dsimp [binaryStop] at rtop;omega),
      Function.update_of_ne (show r+i≠200 by dsimp [binaryStop] at rtop;omega),
      Function.update_of_ne (show r+i≠202 by dsimp [binaryStop] at rtop;omega)] using el)
  exact ⟨z,boundedPath_mono (boundedPath_trans move (boundedPath_trans add0 (boundedPath_trans add1 add2))) (by omega),
    ready,stored,by simp [z,x,v],Function.update_self ..,(regZ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans step,keep⟩
end ANTLocal.Ch15.SEFProduct
