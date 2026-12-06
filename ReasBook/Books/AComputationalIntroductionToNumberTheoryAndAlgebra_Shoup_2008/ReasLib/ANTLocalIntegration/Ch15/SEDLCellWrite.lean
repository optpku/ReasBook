/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowWord
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM

def eraseCell : Block :=stagedTransfer ⟨182,182,186⟩ true
def commitCell : Block :=stagedTransfer ⟨182,229,186⟩ false
def cellTape (pc:ℕ):Program :=
  RandomIntRAM.deterministicCode (eraseCell.emit pc) ++
  (updateWord (pc+9) ++ RandomIntRAM.deterministicCode (commitCell.emit (pc+285)))
def cellTicks (w:ℕ):ℕ := (4+6*(2*w))+(wordTicks w+(4+6*(2*w)))

abbrev Outside (i address len:ℕ) := i < address ∨ address+len ≤ i

structure CellGeometry (ap ax an ay out tmp mod w L stop B : ℕ) : Prop where
  first : CoefficientLayout ap ax out tmp mod w L stop B
  second : CoefficientLayout an ay out tmp mod w L stop B
  outputRoom : out+2*w ≤ B
  cellRoom : ax+2*w ≤ B
  disjoint : ax+2*w ≤ out ∨ out+2*w ≤ ax
  sources : ∀j < w, Outside (ap+j) out (2*w) ∧ Outside (an+j) out (2*w) ∧ Outside (mod+j) out (2*w)
  full : ∀j < 2*w,Outside (ay+j) out (2*w)
  temps : ∀j < w,Outside (an+j) tmp (2*w) ∧ Outside (mod+j) tmp (2*w)
  pivotTmp : ∀j < 2*w,Outside (ay+j) tmp (2*w)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
/-- Overwrite one coefficient of the selected row. Erasing and copying
are part of the tape and its cost; scratch can be reused in the next
column with no assumption that an earlier operation left it zero. -/
theorem write_cell (P:Program) (pc q ap ax an ay out tmp mod w L stop B : ℕ) [Fact q.Prime]
    (p x a y:ZMod q) (m:Memory) (loc:Placed P pc (cellTape pc))
    (geo:CellGeometry ap ax an ay out tmp mod w L stop B)
    (c:CoefficientControls m ap ax out tmp mod w) (nPtr:m 218=(an:ℤ)) (yPtr:m 219=(ay:ℤ)) (xPtr:m 229=(ax:ℤ))
    (pp:NaturalWord m ap w p.val) (xx:NaturalWord m ax (2*w) x.val)
    (nn:NaturalWord m an w (-a).val) (yy:NaturalWord m ay (2*w) y.val)
    (modulus:NaturalWord m mod w q) (fit:2*q ≤ 2^w) (heap:BinaryHeap stop m) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+294,z⟩ (cellTicks w) B ∧ NaturalWord z ax (2*w) (p*x-a*y).val ∧
      BinaryHeap stop z ∧ ∀i,181 < i → Outside i ax (2*w) → Outside i out (2*w) → Outside i tmp (2*w) → z i=m i := by
  obtain ⟨clear,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (eraseCell.emit pc)) loc
  have L1:(RandomIntRAM.deterministicCode (eraseCell.emit pc)).length=9:=rfl
  rw [L1] at rest
  obtain ⟨mac,copy⟩:=placed_append (xs:=updateWord (pc+9)) rest
  have L2:(updateWord (pc+9)).length=276:=rfl
  rw [L2] at copy
  have highO:=geo.first.remainderFits.1
  have highT:=geo.first.numeratorFits.1
  have highP:=geo.first.multiply.qBig
  have highX:=geo.first.multiply.curBig
  have highN:=geo.second.multiply.qBig
  have highY:=geo.second.multiply.curBig
  have highM:=geo.first.divisorFits.1
  obtain ⟨s,erase,zeros,ef⟩:=stagedTransfer_run P pc out out (2*w) B ⟨182,182,186⟩ m true
    (fun i=>clear i.val i.isLt) (by decide) (by decide) (by decide) c.oReg c.oReg c.uReg highO highO
    geo.outputRoom geo.outputRoom (Or.inl le_rfl) safe
  have zeroWord:NaturalWord s out (2*w) 0:=NaturalWord.zero (fun i hi=>zeros i hi)
  have regs (i:ℕ) (lo:128 ≤ i) (hi:i < 259) : s i=m i:=ef i lo (Or.inl (by omega))
  have cfg:CoefficientControls s ap ax out tmp mod w:=by
    constructor
    all_goals apply (regs _ (by decide) (by decide)).trans
    all_goals first|exact c.qReg|exact c.bReg|exact c.oReg|exact c.tReg|exact c.dReg|exact c.wReg|exact c.uReg|exact c.zeroReg|exact c.oneReg|exact c.seedReg
  have hcopy {l z:ℕ} {v:ℕ} (word:NaturalWord m l z v) (lo:259 ≤ l) (d:∀j < z,Outside (l+j) out (2*w)) :
      NaturalWord s l z v :=word.transport (fun j hj=>ef _ (by omega) (d j hj))
  have axAway (j:ℕ) (hj:j < 2*w):Outside (ax+j) out (2*w):=by rcases geo.disjoint with h|h <;> unfold Outside <;> omega
  have safeHeap:BinaryHeap stop s:=by
    intro j lo cap
    by_cases inside:out ≤ j ∧ j < out+2*w
    · have eq:=zeros (j-out) (by omega)
      rw [Nat.add_sub_of_le inside.1] at eq
      simp only [if_true] at eq
      exact ⟨by omega,by omega⟩
    · rw [ef j (by omega) (by omega)];exact heap j lo cap
  have quiet (j:ℕ) (hj:j < w):Away (an+j) out tmp w ∧ Away (mod+j) out tmp w:=by
    have h:=geo.sources j hj
    have t:=geo.temps j hj
    simp only [Outside] at h t
    unfold Away
    exact ⟨⟨by omega,by omega,t.1⟩,⟨by omega,by omega,t.2⟩⟩
  have other(j:ℕ)(hj:j < 2*w):Away (ay+j) out tmp w:=by
    have h:=geo.full j hj
    simp only [Outside] at h
    exact ⟨by omega,by omega,geo.pivotTmp j hj⟩
  obtain ⟨t,calculated,written,hp,mf⟩:=update_word_run P (pc+9) q ap ax an ay out tmp mod w L stop B
    p x a y s mac geo.first geo.second cfg ((regs _ (by decide) (by decide)).trans nPtr) ((regs _ (by decide) (by decide)).trans yPtr)
    (hcopy pp highP (fun j hj=>(geo.sources j hj).1)) (hcopy xx highX axAway)
    (hcopy nn highN (fun j hj=>(geo.sources j hj).2.1)) (hcopy yy highY geo.full) zeroWord
    (hcopy modulus highM (fun j hj=>(geo.sources j hj).2.2)) fit safeHeap (boundedPath_final erase)
    quiet other ⟨highO,highT⟩
  have sameReg (i:ℕ) (l:181 < i) (h:i < 259):t i=m i :=
    (mf i l ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩).trans (regs i (by omega) h)
  obtain ⟨z,commit,new,cf⟩:=stagedTransfer_run P (pc+285) out ax (2*w) B ⟨182,229,186⟩ t false
    (fun i=>copy i.val i.isLt) (by decide) (by decide) (by decide)
    ((sameReg _ (by decide) (by decide)).trans c.oReg) ((sameReg _ (by decide) (by decide)).trans xPtr)
    ((sameReg _ (by decide) (by decide)).trans c.uReg) highO highX geo.outputRoom geo.cellRoom
    (by rcases geo.disjoint with h|h;exact Or.inl (by omega);exact Or.inr h) (boundedPath_final calculated)
  have result:NaturalWord z ax (2*w) (p*x-a*y).val:=written.transport (fun j hj=>new j hj)
  refine ⟨z,boundedPath_trans erase (boundedPath_trans calculated commit),result,?_,?_⟩
  · intro j lo cap
    by_cases inside:ax ≤ j ∧ j < ax+2*w
    · have bits:=result.binary (j-ax) (by omega)
      rw [Nat.add_sub_of_le inside.1] at bits
      omega
    · rw [cf j (by omega) (by omega)];exact hp j lo cap
  · intro j lo axd outd tmpd
    have weaker : Outside j out w := by rcases outd with h|h <;> unfold Outside <;> omega
    exact (cf j (by omega) axd).trans ((mf j lo ⟨by omega,weaker,tmpd⟩).trans (ef j (by omega) outd))
end ANTLocal.Ch15.SEDLElim
