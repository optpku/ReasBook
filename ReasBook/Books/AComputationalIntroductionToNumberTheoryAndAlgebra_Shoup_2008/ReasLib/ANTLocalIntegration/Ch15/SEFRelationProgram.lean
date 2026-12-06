/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFShiftedTrial
import Mathlib.Tactic

/-! The full arithmetic part of one source SEF relation trial. A root
and shift are supplied as ordinary residue words; the calculator tests
their actual squared and shifted residue, stores all exponents, and
appends the shift coordinate 1 used by the parity solver. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM CRT.BinaryMerge
open SmoothTrialDivision AntStatements.Ch15

def appendShift : Block := ⟨1,fun _ => [.deterministic (.arithmetic .add (.constant 1) (.constant 0) (.indirect 13))]⟩
def sourceTrial := seq shiftedTrial appendShift

def ticks (w k : ℕ) := candidateTicks w + (6+(((10*w+11)*(w+1)+7)*k+4*w+5))+1

private def Accurate (b : Block) := ∀ pc, (ANTLocal.RandomIntRAM.deterministicCode (b.emit pc)).length=b.length
private theorem sequenced {a b : Block} (ha : Accurate a) (hb : Accurate b) : Accurate (seq a b) := by
  intro pc
  simpa [seq,ANTLocal.RandomIntRAM.deterministicCode] using congrArg₂ Nat.add (ha pc) (hb (pc+a.length))

set_option maxHeartbeats 1100000 in
private theorem callLength (sq : Bool) : Accurate (call sq) := by
  apply sequenced (fun _ => rfl)
  apply sequenced (fun _ => rfl)
  exact sequenced (fun _ => rfl) (fun _ => rfl)
private theorem candidateLength : Accurate candidateBlock := sequenced (callLength true) (callLength false)
private theorem scanLength : Accurate scanBlock := sequenced (fun _ => rfl) (fun _ => rfl)
private theorem shiftedLength : Accurate shiftedTrial := sequenced candidateLength scanLength

private theorem sites {P : Program} {pc : ℕ} (loc : Occurs P pc sourceTrial) :
    Occurs P pc candidateBlock ∧ Occurs P (pc+306) (controlTape (copyWrites scanMoves)) ∧
    Occurs P (pc+312) relationTrial ∧ Occurs P (pc+349) appendShift := by
  obtain ⟨both,append⟩ := occurs_seq (a:=shiftedTrial) loc (shiftedLength pc)
  obtain ⟨compute,setup⟩ := occurs_seq (a:=candidateBlock) both (candidateLength pc)
  obtain ⟨cfg,trial⟩ := occurs_seq (a:=controlTape (copyWrites scanMoves)) setup rfl
  exact ⟨compute,cfg,trial,append⟩

private theorem smoothEquiv (a y : ℕ) : Smooth y a ↔ sourceSEFSmooth y a := by
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun p prime dvd => h p (Nat.mem_primeFactors.mpr ⟨prime,dvd,ha.ne'⟩)⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1600000 in
theorem sourceTrial_run (P : Program) (pc w B t f n y : ℕ) [NeZero n] (hn : 1<n)
    (α δ : (ZMod n)ˣ) (m : Memory) (loc : Occurs P pc sourceTrial) (physical : Ports m w)
    (a : NaturalWord m (bank w 0) (2*w) α.val.val) (d : NaturalWord m (bank w 1) (2*w) δ.val.val)
    (modulus : NaturalWord m (bank w 5) w n) (width : 0<w) (space : 2*n ≤ 2^w)
    (heap : BinaryHeap (binaryStop w) m) (safe : StoreBound B m) (room : binaryStop w ≤ B)
    (tp : m 198=(t:ℤ)) (te : m 199=((t+(primeList y).length:ℕ):ℤ)) (fp : m 200=(f:ℤ))
    (tt : binaryStop w ≤ t) (ff : binaryStop w ≤ f)
    (tc : t+(primeList y).length ≤ B) (fc : f+(primeList y).length+1 ≤ B)
    (apart : t+(primeList y).length ≤ f ∨ f+(primeList y).length+1 ≤ t)
    (primeCap : 2*y ≤ B) (table : ∀ i<(primeList y).length, m (t+i)=((primeList y).getD i 0:ℤ)) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+350,z⟩ (ticks w (primeList y).length) B ∧
      (z 4=1 ↔ α^2*δ∈sourceSEFSmoothUnits n y) ∧
      (z 4=0 ↔ α^2*δ∉sourceSEFSmoothUnits n y) ∧
      (∀ j : Fin (sourceSEFFactorBase y).card, z (f+j.val)=sourceSEFExponents n y δ (α^2) j) ∧
      z (f+(sourceSEFFactorBase y).card)=1 ∧
      ∀ i, 187 ≤ i → (i<bank w 2 ∨ bank w 5 ≤ i) → (i<f ∨ f+(primeList y).length+1 ≤ i) → z i=m i := by
  classical
  letI : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let ps := primeList y
  let R := α^2*δ
  let value := (α.val.val*α.val.val%n)*δ.val.val%n
  have ident : R.val.val=value := shifted_value n α δ
  have nonzero : 0<value := by
    rw [← ident]
    exact Nat.pos_of_ne_zero fun h => R.ne_zero ((ZMod.val_eq_zero _).mp h)
  have eq : Smooth y value ↔ R∈sourceSEFSmoothUnits n y := by
    rw [← ident,smoothEquiv]
    simp [sourceSEFSmoothUnits]
  obtain ⟨compute,cfg,trial,append⟩ := sites loc
  obtain ⟨u,pp,word,bits,ctrl,cfr⟩ := candidate_run P pc w B α.val.val δ.val.val n m compute physical
    a d modulus (by omega) width space (ZMod.val_lt _) (ZMod.val_lt _) heap safe room
  have orig (i : ℕ) (lo : 187 ≤ i) (hi : i<259) : u i=m i := cfr i lo (.inl (by dsimp [bank];omega))
  have scForm (p : ℕ×ℕ) (hp : p∈scanMoves) : p.1<128 ∧ 128 ≤ p.2 := by
    simp only [scanMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let mid := snapshotMemory u scanMoves u
  obtain ⟨reset,fr⟩ := snapshotCopies_run P (pc+306) 128 B scanMoves u cfg scForm (boundedPath_final pp)
  have high (i : ℕ) (lo : 128 ≤ i) : mid i=u i := by apply fr;simp [scanMoves];omega
  have src := ctrl.bankPtr 3 (by decide)
  have dst := ctrl.bankPtr 2 (by decide)
  have ct : FactorPorts mid (bank w 3) (bank w 2) w t (t+ps.length) f := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simpa [mid,snapshotMemory,scanMoves] using src
    · simpa [mid,snapshotMemory,scanMoves] using dst
    · simpa [mid,snapshotMemory,scanMoves] using ctrl.width
    · simpa [mid,snapshotMemory,scanMoves] using (orig 198 (by decide) (by decide)).trans tp
    · simpa [mid,snapshotMemory,scanMoves,ps] using (orig 199 (by decide) (by decide)).trans te
    · simpa [mid,snapshotMemory,scanMoves] using (orig 200 (by decide) (by decide)).trans fp
  have limit : bank w 5+2*w ≤ binaryStop w := by simp [bank,binaryStop];omega
  have outside (i : ℕ) (lo : binaryStop w ≤ i) : mid i=m i :=
    (high i (by dsimp [binaryStop] at lo;omega)).trans (cfr i (by dsimp [binaryStop] at lo;omega) (.inr (by omega)))
  obtain ⟨v,out,tmp,divide,switched,vc,yes,no,ret,exponents,unchanged⟩ := relationTrial_run P (pc+312) B
    (bank w 3) (bank w 2) w t f value y ps mid trial (boundedPath_final reset) ct nonzero (by dsimp [bank];omega) (by dsimp [bank];omega)
    (by dsimp [binaryStop] at tt;omega) (by dsimp [binaryStop] at ff;omega)
    (by dsimp [bank,binaryStop] at tt ff room ⊢;omega) (by dsimp [bank,binaryStop] at tt ff room ⊢;omega) tc (by change f+ps.length+1 ≤ B at fc;omega)
    (.inr (by simp [bank];omega)) (by change t+ps.length ≤ f ∨ f+ps.length+1 ≤ t at apart;omega)
    (by intro i hi; constructor <;> constructor <;> right <;> dsimp [bank,binaryStop] at tt ff room ⊢ <;> omega)
    (primeList_spec y).2 (primeList_spec y).1
    (fun p hp => by have := ((primeList_spec y).2 p).mp hp;omega)
    (fun i hi => (outside _ (by omega)).trans (table i hi))
    (word.transport fun i hi => high _ (by dsimp [bank];omega))
  let z := Function.update v (f+ps.length) (1:ℤ)
  have line : P.getD (pc+349) .halt=.arithmetic .add (.constant 1) (.constant 0) (.indirect 13) := append ⟨0,by decide⟩
  have last : BoundedPath P ⟨pc+349,v⟩ ⟨pc+350,z⟩ 1 B := registerWrite_path line (x:=1) (y:=0) rfl rfl rfl
    (by simp only [address,vc.output,Int.natCast_nonneg,if_true,Int.toNat_natCast]) (boundedPath_final divide) (by change 1 ≤ B;omega)
  have len : ps.length=(sourceSEFFactorBase y).card := by simp [ps,primeList]
  have frame (i : ℕ) (ne : i ≠ f+ps.length) : z i=v i := Function.update_of_ne ne _ _
  have zz := frame 4 (by dsimp [binaryStop] at ff;omega)
  refine ⟨z,?_,by rw [zz];exact yes.trans eq,by rw [zz];exact no.trans (not_congr eq),?_,?_,?_⟩
  · exact boundedPath_trans (boundedPath_trans pp (boundedPath_trans reset divide)) last
  · intro j
    have less : j.val<ps.length := len.symm ▸ j.isLt
    rw [frame _ (by omega),exponents _ less]
    change (value.factorization ps[j.val]:ℤ)=(R.val.val.factorization (sourceSEFPrimeAt y j):ℤ)
    rw [ident]
    simp [ps,primeList]
  · rw [← len]
    exact Function.update_self ..
  · intro i lo legacy away
    change i<f ∨ f+ps.length+1 ≤ i at away
    rw [frame _ (by omega)]
    apply (unchanged i (by omega) ?_ (by omega)).trans ((high i (by omega)).trans (cfr i lo legacy))
    constructor <;> dsimp [bank] at legacy ⊢ <;> omega

end ANTLocal.Ch15.SEFProduct
