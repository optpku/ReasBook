/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectionFrame
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal.IntRAM
open CRT.BitRAM (NaturalWord)
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open SEFProduct
open AntStatements.Ch15.SEFParityRows (encodeBit entryBit fillRow fillRow_run)
def record := seq fillRow archive

private theorem ready_fill {n y w t f B D} {m z : Memory} (s : Ready n y w t f B m)
    (safe : StoreBound B z) (tableEnd : t+(primeList y).length ≤ D)
    (frame : ∀ i, 188 ≤ i → i≠206 → i≠210 → i≠211 → i<D → z i=m i) : Ready n y w t f B z := by
  have tt:=s.tab.aboveT
  have low (i : ℕ) (lo : 259 ≤ i) (hi : i<D) := frame i (by omega) (by omega) (by omega) (by omega) hi
  have cc:=s.ctrl
  have base : 259≤D := by dsimp [binaryStop] at tt;omega
  have ctrl : Ports z w := by
    constructor
    · intro i hi;exact (frame _ (by omega) (by omega) (by omega) (by omega) (by dsimp [binaryStop] at tt;omega)).trans (cc.bankPtr i hi)
    all_goals apply (frame _ (by decide) (by decide) (by decide) (by decide) (lt_of_lt_of_le (by decide) base)).trans
    all_goals first|exact cc.width|exact cc.wide|exact cc.zero|exact cc.one|exact cc.seed
  have tab:=s.tab
  refine ⟨ctrl,⟨(frame _ (by decide) (by decide) (by decide) (by decide) (by dsimp [binaryStop] at tt;omega)).trans tab.tablePtr,
    (frame _ (by decide) (by decide) (by decide) (by decide) (by dsimp [binaryStop] at tt;omega)).trans tab.tableEnd,
    (frame _ (by decide) (by decide) (by decide) (by decide) (by dsimp [binaryStop] at tt;omega)).trans tab.destPtr,
    tab.aboveT,tab.aboveF,tab.tableBound,tab.destBound,tab.apart,tab.primes,
    fun i hi=>(low _ (by dsimp [binaryStop] at tt;omega) (by omega)).trans (tab.contents i hi)⟩,
    s.nw.transport (fun i hi=>low _ (by dsimp [bank];omega) (by dsimp [bank,binaryStop] at tt ⊢;omega)),?_,?_,safe,s.room⟩
  · intro b hb j hj hj'
    apply (low _ (by dsimp [bank];omega) _).trans (s.pad b hb j hj hj')
    interval_cases b <;>dsimp [bank,binaryStop] at tt ⊢ <;>omega
  · intro i lo hi;rw [low _ lo (by omega)];exact s.heap i lo hi

theorem record_run (P : Program) (pc n y w t B a d : ℕ) (H : List ℕ) (m : Memory)
    (loc : Occurs P pc record) (s : Ready n y w t (eAddr t y H.length) B m)
    (ct : Counters t y w H.length m) (old : History t n y w d H m) (fresh : H.length<rowCount y)
    (ar : SEFProposal.AcceptedRow n y a d (eAddr t y H.length) m) (good : acceptPair a d n y)
    (aw : NaturalWord m (bank w 0) (2*w) a) (dw : NaturalWord m (bank w 1) (2*w) d)
    (fit : a<2^w) (cap : flags t y w+rowCount y ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+36,z⟩ (12+8*columns y+6*rowCount y+(7+6*w)) B ∧
      Ready n y w t (eAddr t y (H.length+1)) B z ∧ Counters t y w (H.length+1) z ∧
      History t n y w d (H++[a]) z ∧ NaturalWord z (bank w 1) (2*w) d ∧
      ∀ i, (212 ≤ i ∧ i<259 ∨ flags t y w ≤ i) → z i=m i := by
  let i:=H.length
  let E:=eAddr t y i
  let A:=aAddr t y w i
  let D:=mAddr t y w i
  obtain ⟨load,save⟩:=occurs_seq (a:=fillRow) loc rfl
  change Occurs P (pc+24) archive at save
  have er:=e_before_root fresh t
  have am:=a_before_matrix fresh t w
  have mf:=m_before_flags fresh t w
  have te : t+primeCount y≤E := by dsimp [E,eAddr,exponents];omega
  have rbase : roots t y ≤ A := by dsimp [A,aAddr];omega
  have mbase : matrix t y w ≤ D := by dsimp [D,mAddr];omega
  change E+2*columns y ≤ roots t y at er
  change A+w ≤ matrix t y w at am
  change D+rowWidth y ≤ flags t y w at mf
  have top:=s.tab.aboveT
  have early (j : ℕ) (hj:j<columns y) : m (E+j)=(coefficient n y a d j:ℤ) := by
    obtain ⟨factors,one⟩:=ar good
    by_cases h : j<(primeList y).length
    · simpa [coefficient,h] using factors j h
    · have e : j=(primeList y).length := by dsimp [columns,primeCount] at hj;omega
      subst j;simpa [coefficient] using one
  obtain ⟨u,loadPath,newRow,values,identity,frame⟩:=fillRow_run P pc E D (columns y) (rowCount y) i B m load
    s.tab.destPtr ct.row ct.d ct.count ct.index fresh (by dsimp [binaryStop] at top;omega) (by omega)
    (by dsimp [rowWidth] at mf;omega) (fun j hj=>by rw [early j hj];positivity) s.safe
  have front (j : ℕ) (lo:188 ≤ j) (n6:j≠206) (n0:j≠210) (n1:j≠211) (lt:j<D) :=
    frame j lo n6 n0 n1 (.inl lt)
  have su:=ready_fill s (boundedPath_final loadPath) (show t+(primeList y).length ≤ D by change t+primeCount y ≤ D;omega) front
  have ctl (j : ℕ) (lo:188 ≤ j) (hi:j<206) := front j lo (by omega) (by omega) (by omega) (by dsimp [binaryStop] at top;omega)
  have words (b : ℕ) (hb:b<2) (j : ℕ) (hj:j<2*w) :=
    front (bank w b+j) (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [bank];omega)
      (by interval_cases b <;>dsimp [bank,binaryStop] at top ⊢ <;>omega)
  obtain ⟨z,arc,sz,root,nextA,nextI,keepStep,keep⟩:=archive_run P (pc+24) n y w t E B a A i u save su
    ((aw.transport (words 0 (by decide))).fit_narrow (by omega) fit)
    ((ctl 202 (by decide) (by decide)).trans ct.root) ((ctl 204 (by decide) (by decide)).trans ct.index)
    ((ctl 205 (by decide) (by decide)).trans ct.d) (by change E+2*columns y≤A;omega) te (by omega) (by dsimp [i];omega)
  have lowZ (j : ℕ) (lo:259 ≤ j) (away:j<A ∨ A+w ≤ j) :=
    keep j (by omega) (by omega) (by omega) (by omega) away
  have zctl (j : ℕ) (lo:188 ≤ j) (hi:j<259) (h2:j≠202) (h0:j≠200) (h4:j≠204) :=
    keep j lo h2 h0 h4 (.inl (by dsimp [binaryStop] at top;omega))
  have oldKeep : History t n y w d H z := by
    apply old.frame
    intro j hj
    have geom : (259≤j) ∧ (j<A ∨ A+w≤j) ∧ j<D := by
      rcases hj with he|ha|hm
      · change exponents t y ≤ j ∧ j<E at he
        dsimp [exponents] at he;dsimp [binaryStop] at top;omega
      · change roots t y ≤ j ∧ j<A at ha
        dsimp [binaryStop] at top;omega
      · change matrix t y w ≤ j ∧ j<D at hm
        dsimp [binaryStop] at top;omega
    exact (lowZ _ geom.1 geom.2.1).trans (front j (by omega) (by omega) (by omega) (by omega) geom.2.2)
  have evalue (j : ℕ) (hj:j<columns y) : z (E+j)=(coefficient n y a d j:ℤ) := by
    have elo : 259≤E+j := by dsimp [binaryStop] at top;omega
    exact (lowZ (E+j) elo (.inl (by omega))).trans
      ((front (E+j) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (early j hj))
  have pvalue (j : ℕ) (hj:j<columns y) : z (D+j)=encodeBit (entryBit (coefficient n y a d j:ℤ)) := by
    exact (lowZ (D+j) (by dsimp [binaryStop] at top;omega) (.inr (by omega))).trans
      ((values j hj).trans (by rw [early j hj]))
  have dvalue (j : ℕ) (hj:j<rowCount y) : z (D+columns y+j)=encodeBit (decide (i=j)) := by
    exact (lowZ (D+columns y+j) (by dsimp [binaryStop] at top;omega) (.inr (by omega))).trans (identity j hj)
  have nxt := oldKeep.append_root a fresh root evalue pvalue dvalue
  refine ⟨z,boundedPath_trans loadPath arc,by simpa [eNext,columns,primeCount,stride] using sz,
    ⟨by simpa [aNext] using nextA,nextI,keepStep,?_,?_⟩,nxt,?_,?_⟩
  · rw [mNext]
    exact (zctl 206 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simpa [rowWidth,Nat.add_assoc] using newRow)
  · exact (zctl 207 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((front 207 (by decide) (by decide) (by decide) (by decide)
      (by dsimp [binaryStop] at top;omega)).trans ct.count)
  · exact dw.transport (fun j hj=>(lowZ _ (by dsimp [bank];omega) (.inl (by dsimp [bank,binaryStop] at top ⊢;omega))).trans (words 1 (by decide) j hj))
  · intro j guard
    rcases guard with ⟨g1,g2⟩|after
    · exact (zctl j (by omega) g2 (by omega) (by omega) (by omega)).trans
        (front _ (by omega) (by omega) (by omega) (by omega) (by dsimp [binaryStop] at top;omega))
    · have hi : 259 ≤ j := by dsimp [binaryStop] at top;omega
      exact (lowZ j hi (.inr (by omega))).trans (frame j (by omega) (by omega) (by omega) (by omega) (.inr (by dsimp [rowWidth] at mf;omega)))

end ANTLocal.Ch15.SEFCollection
