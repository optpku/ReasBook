/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRelationProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_Choice
import Mathlib.Tactic

/-! Raw residues can have a zero shifted representative. Test its actual
binary width before entering repeated prime division. All rejected raw
residue pairs now return, including zero and non-units. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.AdaptiveDivision (scanRemainder scanWidth trimmedWidth trimBlock)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM CRT.BinaryMerge
open SmoothTrialDivision AntStatements.Ch15
open Ch3.SignedArithmetic (twoWay twoWay_run accurate accurate_seq)

def positiveRows := seq scanBlock appendShift
def reject : Block := ⟨1, fun _ => [.deterministic (.arithmetic .add (.constant 0) (.constant 0) (.direct 4))]⟩
def guardRows := twoWay .eq (.direct trimmedWidth) (.constant 0) positiveRows reject
def measureMoves : List (ℕ×ℕ) := [(scanRemainder,193),(scanWidth,196)]
def measure := seq (controlTape (copyWrites measureMoves)) trimBlock
def guardedRows := seq measure guardRows
def rawTrial := seq candidateBlock guardedRows

def baseCost (w k : ℕ) := 6+(((10*w+11)*(w+1)+7)*k+4*w+5)+1
def guardedCost (w k : ℕ) := 4+6*w+(baseCost w k+2)

structure Table (m : Memory) (w B t f y : ℕ) : Prop where
  tablePtr : m 198=(t:ℤ)
  tableEnd : m 199=((t+(primeList y).length:ℕ):ℤ)
  destPtr : m 200=(f:ℤ)
  aboveT : binaryStop w ≤ t
  aboveF : binaryStop w ≤ f
  tableBound : t+(primeList y).length ≤ B
  destBound : f+(primeList y).length+1 ≤ B
  apart : t+(primeList y).length ≤ f ∨ f+(primeList y).length+1 ≤ t
  primes : 2*y ≤ B
  contents : ∀ i<(primeList y).length, m (t+i)=((primeList y).getD i 0:ℤ)

def Framed (w f k : ℕ) (m z : Memory) : Prop := ∀ i, 187 ≤ i →
  (i<bank w 2 ∨ bank w 5 ≤ i) → (i<f ∨ f+k+1 ≤ i) → z i=m i

structure Output (w f y value : ℕ) (m z : Memory) : Prop where
  yes : z 4=1 ↔ Smooth y value
  no : z 4=0 ↔ ¬Smooth y value
  row : Smooth y value → ∀ (i : ℕ) (hi : i<(primeList y).length),
      z (f+i)=(value.factorization (primeList y)[i]:ℤ)
  shift : Smooth y value → z (f+(primeList y).length)=1
  frame : Framed w f (primeList y).length m z

private theorem preservedTable {m u : Memory} {w B t f y : ℕ} (tab : Table m w B t f y)
    (fr : ∀ i, 187 ≤ i → (i<bank w 2 ∨ bank w 5 ≤ i) → u i=m i) : Table u w B t f y := by
  have reg (i : ℕ) (lo : 187 ≤ i) (hi : i<259) := fr i lo (.inl (by dsimp [bank];omega))
  have top := tab.aboveT
  exact ⟨(reg 198 (by decide) (by decide)).trans tab.tablePtr,(reg 199 (by decide) (by decide)).trans tab.tableEnd,
    (reg 200 (by decide) (by decide)).trans tab.destPtr,tab.aboveT,tab.aboveF,tab.tableBound,tab.destBound,
    tab.apart,tab.primes,fun i hi => (fr _ (by dsimp [binaryStop] at top;omega) (.inr (by dsimp [binaryStop,bank] at top ⊢;omega))).trans (tab.contents i hi)⟩

private theorem positive_run (P : Program) (pc w B f t y value : ℕ) (m : Memory)
    (pos : 0<value) (loc : Occurs P pc positiveRows) (ctrl : Ports m w)
    (tab : Table m w B t f y) (word : NaturalWord m (bank w 3) w value)
    (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+44,z⟩ (baseCost w (primeList y).length) B ∧ Output w f y value m z := by
  let ps:=primeList y
  obtain ⟨head,last⟩ := occurs_seq (a:=scanBlock) loc (accurate_seq (fun _ => rfl) (fun _ => rfl) _)
  obtain ⟨cfg,trial⟩ := occurs_seq (a:=controlTape (copyWrites scanMoves)) head rfl
  have hform (p : ℕ×ℕ) (hp : p∈scanMoves) : p.1<128 ∧ 128 ≤ p.2 := by
    simp only [scanMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let mid := snapshotMemory m scanMoves m
  obtain ⟨init,keep⟩ := snapshotCopies_run P pc 128 B scanMoves m cfg hform safe
  have high (i : ℕ) (hi : 128 ≤ i) : mid i=m i := by apply keep;simp [scanMoves];omega
  have ct : FactorPorts mid (bank w 3) (bank w 2) w t (t+ps.length) f := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simpa [mid,snapshotMemory,scanMoves] using ctrl.bankPtr 3 (by decide)
    · simpa [mid,snapshotMemory,scanMoves] using ctrl.bankPtr 2 (by decide)
    · simpa [mid,snapshotMemory,scanMoves] using ctrl.width
    · simpa [mid,snapshotMemory,scanMoves] using tab.tablePtr
    · simpa [mid,snapshotMemory,scanMoves,ps] using tab.tableEnd
    · simpa [mid,snapshotMemory,scanMoves] using tab.destPtr
  have top := tab.aboveT
  have dst := tab.aboveF
  have fb := tab.destBound
  have tables := tab.apart
  obtain ⟨v,out,tmp,divide,_,vc,yes,no,_,exponents,fr⟩ := relationTrial_run P (pc+6) B
    (bank w 3) (bank w 2) w t f value y ps mid trial (boundedPath_final init) ct pos
    (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [binaryStop] at top;omega) (by dsimp [binaryStop] at dst;omega)
    (by dsimp [bank,binaryStop] at room ⊢;omega) (by dsimp [bank,binaryStop] at room ⊢;omega)
    tab.tableBound (by change f+ps.length+1 ≤ B at fb;omega)
    (.inr (by dsimp [bank];omega)) (by change t+ps.length ≤ f ∨ f+ps.length+1 ≤ t at tables;omega)
    (by intro i hi;constructor <;> constructor <;> right <;> dsimp [bank,binaryStop] at top dst ⊢ <;> omega)
    (primeList_spec y).2 (primeList_spec y).1 (fun p hp => by have := ((primeList_spec y).2 p).mp hp;have := tab.primes;omega)
    (fun i hi => (high _ (by dsimp [binaryStop] at top;omega)).trans (tab.contents i hi))
    (word.transport fun i hi => high _ (by dsimp [bank];omega))
  let z:=Function.update v (f+ps.length) (1:ℤ)
  have line : P.getD (pc+43) .halt=.arithmetic .add (.constant 1) (.constant 0) (.indirect 13) := last ⟨0,by decide⟩
  have push : BoundedPath P ⟨pc+43,v⟩ ⟨pc+44,z⟩ 1 B := registerWrite_path line (x:=1) (y:=0) rfl rfl rfl
    (by simp only [address,vc.output,Int.natCast_nonneg,if_true,Int.toNat_natCast]) (boundedPath_final divide)
    (by change 1 ≤ B;dsimp [binaryStop] at room;omega)
  have unchanged (i : ℕ) (off : i ≠ f+ps.length) : z i=v i := Function.update_of_ne off _ _
  have zz := unchanged 4 (by dsimp [binaryStop] at dst;omega)
  refine ⟨z,boundedPath_trans (boundedPath_trans init divide) push,⟨by rw [zz];exact yes,by rw [zz];exact no,
    fun _ i hi => (unchanged _ (by change i<ps.length at hi;omega)).trans (exponents i hi),fun _ => Function.update_self ..,?_⟩⟩
  intro i lo outside away
  change i<f ∨ f+ps.length+1 ≤ i at away
  rw [unchanged _ (by omega)]
  apply (fr i (by omega) ?_ (by omega)).trans (high _ (by omega))
  constructor <;> dsimp [bank] at outside ⊢ <;> omega

private theorem measure_run (P : Program) (pc w B a : ℕ) (m : Memory)
    (loc : Occurs P pc measure) (ctrl : Ports m w) (word : NaturalWord m (bank w 3) w a)
    (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+9,z⟩ (4+6*w) B ∧ z trimmedWidth=(a.size:ℤ) ∧
      ∀ i, 128 ≤ i → z i=m i := by
  obtain ⟨cfg,trim⟩ := occurs_seq (a:=controlTape (copyWrites measureMoves)) loc rfl
  let mid := snapshotMemory m measureMoves m
  have form (p : ℕ×ℕ) (hp : p∈measureMoves) : p.1<128 ∧ 128 ≤ p.2 := by
    simp only [measureMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide
  obtain ⟨init,keep⟩ := snapshotCopies_run P pc 128 B measureMoves m cfg form safe
  have high (i : ℕ) (hi : 128 ≤ i) : mid i=m i := by apply keep;simp [measureMoves,scanRemainder,scanWidth];omega
  have raw : NaturalWord mid (bank w 3) w a := word.transport fun i hi => high _ (by dsimp [bank];omega)
  have atRem : mid scanRemainder=(bank w 3:ℤ) := by simpa [mid,measureMoves,snapshotMemory,scanRemainder,scanWidth] using ctrl.bankPtr 3 (by decide)
  have atWid : mid scanWidth=(w:ℤ) := by simpa [mid,measureMoves,snapshotMemory,scanRemainder,scanWidth] using ctrl.width
  obtain ⟨z,path,sz,fr⟩ := ANT.Ch4.InverseReadout.trimBlock_bounded P (pc+2) (bank w 3) w a B mid trim
    (by dsimp [bank];omega) atRem atWid raw.value raw.binary (boundedPath_final init) (by dsimp [bank,binaryStop] at room ⊢;omega)
  refine ⟨z,boundedPath_mono (boundedPath_trans init path) (by change 2+(2+6*w) ≤ 4+6*w;omega),sz,?_⟩
  intro i hi
  exact (fr i (by dsimp [ptr];omega) (by dsimp [trimmedWidth];omega)).trans (high i hi)

private theorem guardedRows_run (P : Program) (pc w B f t y value : ℕ) (m : Memory)
    (loc : Occurs P pc guardedRows) (ctrl : Ports m w) (tab : Table m w B t f y)
    (word : NaturalWord m (bank w 3) w value) (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+56,z⟩ (guardedCost w (primeList y).length) B ∧ Output w f y value m z := by
  obtain ⟨test,decision⟩ := occurs_seq (a:=measure) loc rfl
  obtain ⟨u,trim,sz,fr⟩ := measure_run P pc w B value m test ctrl word safe room
  have ctrl' : Ports u w := ⟨fun i hi => (fr _ (by omega)).trans (ctrl.bankPtr i hi),
    (fr _ (by decide)).trans ctrl.width,(fr _ (by decide)).trans ctrl.wide,(fr _ (by decide)).trans ctrl.zero,
    (fr _ (by decide)).trans ctrl.one,(fr _ (by decide)).trans ctrl.seed⟩
  have tab' := preservedTable tab (u:=u) (fun i hi _ => fr i (by omega))
  have word' : NaturalWord u (bank w 3) w value := word.transport (fun i hi => fr _ (by dsimp [bank];omega))
  have goal := twoWay_run P (pc+9) B (baseCost w (primeList y).length) u .eq (.direct trimmedWidth) (.constant 0)
    (value.size:ℤ) 0 positiveRows reject (Output w f y value u) decision
    (accurate_seq (accurate_seq (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)) (congrArg some sz) rfl (boundedPath_final trim) ?_ ?_
  · obtain ⟨z,path,data⟩ := goal
    exact ⟨z,boundedPath_trans trim path,{ data with frame:= fun i hi before after => (data.frame i hi before after).trans (fr _ (by omega)) }⟩
  · intro cond e pos
    have val : 0<value := Nat.pos_of_ne_zero (fun eq => by simp [eq,comparison] at cond)
    exact positive_run P e w B f t y value u val pos ctrl' tab' word' (boundedPath_final trim) room
  · intro cond e neg
    have zero : value=0 := by
      by_contra nz
      have size := Nat.size_pos.mpr (Nat.pos_of_ne_zero nz)
      simp [comparison] at cond
      omega
    have op : P.getD e .halt=.arithmetic .add (.constant 0) (.constant 0) (.direct 4) := neg ⟨0,by decide⟩
    let z := Function.update u 4 (0:ℤ)
    have fail : BoundedPath P ⟨e,u⟩ ⟨e+1,z⟩ 1 B := registerWrite_path op (x:=0) (y:=0) rfl rfl rfl rfl
      (boundedPath_final trim) (Nat.zero_le _)
    have ng : ¬Smooth y value := fun h => by have := h.1;omega
    have v0 : z 4=0 := Function.update_self ..
    exact ⟨z,boundedPath_mono fail (by dsimp [baseCost];omega),
      ⟨by simp [ng,v0],by simp [ng,v0],fun h => (ng h).elim,fun h => (ng h).elim,
        fun i hi _ _ => Function.update_of_ne (by omega : i ≠ 4) _ _⟩⟩

set_option maxHeartbeats 1000000 in
/-- Complete on arbitrary residue inputs, even when the candidate is zero;
the rejection branch returns before performing any exact division. -/
theorem rawTrial_run (P : Program) (pc w B t f a d n y : ℕ) (m : Memory)
    (loc : Occurs P pc rawTrial) (ctrl : Ports m w) (tables : Table m w B t f y)
    (aw : NaturalWord m (bank w 0) (2*w) a) (dw : NaturalWord m (bank w 1) (2*w) d)
    (nw : NaturalWord m (bank w 5) w n) (pos : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w)
    (ar : a<n) (dr : d<n) (heap : BinaryHeap (binaryStop w) m) (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+362,z⟩ (candidateTicks w+guardedCost w (primeList y).length) B ∧
      Output w f y ((a*a%n)*d%n) m z := by
  have ck (s : Bool) : accurate (call s) := by
    apply accurate_seq (fun _ => rfl);apply accurate_seq (fun _ => rfl);exact accurate_seq (fun _ => rfl) (fun _ => rfl)
  obtain ⟨c,g⟩ := occurs_seq (a:=candidateBlock) loc (accurate_seq (ck true) (ck false) _)
  obtain ⟨u,first,value,_,ctrl',fr⟩ := candidate_run P pc w B a d n m c ctrl aw dw nw pos width cap ar dr heap safe room
  obtain ⟨z,last,done⟩ := guardedRows_run P (pc+306) w B f t y _ u g ctrl' (preservedTable tables fr) value (boundedPath_final first) room
  exact ⟨z,boundedPath_trans first last,{done with frame:=fun i hi away second => (done.frame i hi away second).trans (fr i hi away)}⟩

end ANTLocal.Ch15.SEFProduct
