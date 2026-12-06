/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParityLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFArchiveRow
import Mathlib.Tactic

/-! Write [row mod 2 | e_i] into the elimination workspace while
retaining the original exponent row and accepted-root archive. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM CRT.BinaryMerge
open Ch3.SignedArithmetic (accurate accurate_seq)

def copySetup := [(30,200),(31,206),(32,205)]
def loadParity : Block := ⟨8,fun pc=>(parityCopy pc).map .deterministic⟩
def saveTail := op (.arithmetic .add (.direct 31) (.constant 0) (.direct 210))
def eraseTail := stagedTransfer ⟨210,210,207⟩ true
def diagonal : Block := ⟨3,fun _=>[
  .deterministic (.arithmetic .add (.direct 210) (.direct 204) (.direct 211)),
  .deterministic (.arithmetic .add (.constant 1) (.constant 0) (.indirect 211)),
  .deterministic (.arithmetic .add (.direct 210) (.direct 207) (.direct 206))]⟩
def fillRow := seq (controlTape (copyWrites copySetup)) (seq loadParity (seq saveTail (seq eraseTail diagonal)))

theorem fillRow_run (P : Program) (pc A D d n i B : ℕ) (m : Memory)
    (loc : Occurs P pc fillRow) (src : m 200=(A:ℤ)) (dst : m 206=(D:ℤ)) (columns : m 205=(d:ℤ))
    (rows : m 207=(n:ℤ)) (idx : m 204=(i:ℤ)) (selected : i<n) (lo : 259 ≤ A)
    (apart : A+d ≤ D) (room : D+d+n ≤ B) (pos : ∀ j<d, 0 ≤ m (A+j)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+24,z⟩ (12+8*d+6*n) B ∧ z 206=((D+d+n:ℕ):ℤ) ∧
      (∀ j<d, z (D+j)=encodeBit (entryBit (m (A+j)))) ∧
      (∀ k<n, z (D+d+k)=encodeBit (decide (i=k))) ∧
      ∀ j, 188 ≤ j → j≠206 → j≠210 → j≠211 → (j<D ∨ D+d+n ≤ j) → z j=m j := by
  obtain ⟨setup,rest⟩ := occurs_seq (a:=controlTape (copyWrites copySetup)) loc rfl
  obtain ⟨pa,rest⟩ := occurs_seq (a:=loadParity) rest rfl
  obtain ⟨st,rest⟩ := occurs_seq (a:=saveTail) rest rfl
  obtain ⟨cl,di⟩ := occurs_seq (a:=eraseTail) rest rfl
  change Occurs P (pc+3) loadParity at pa
  have plc : AKS.IntProgram.Placed P (pc+3) (parityCopy (pc+3)) := by
    intro k hk
    have eq:=pa ⟨k,hk⟩
    change _=(ANTLocal.RandomIntRAM.deterministicCode ((parityCopy (pc+3)).map _)).getD k _ at eq
    simpa [ANTLocal.RandomIntRAM.deterministicCode,List.map_map,Function.comp_def] using eq
  have sh (q : ℕ×ℕ) (h : q∈copySetup) : q.1<128 ∧ 128≤q.2 := by
    simp only [copySetup,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl <;> decide
  let pre:=snapshotMemory m copySetup m
  obtain ⟨p,kp⟩ := snapshotCopies_run P pc 128 B copySetup m setup sh safe
  have preKeep (j : ℕ) (hj : 128≤j) : pre j=m j := by apply kp;simp [copySetup];omega
  obtain ⟨u,cop,endD,values,fr⟩ := parityCopy_run P (pc+3) B plc d A D pre
    (by simpa [pre,snapshotMemory,copySetup] using src) (by simpa [pre,snapshotMemory,copySetup] using dst)
    (by simpa [pre,snapshotMemory,copySetup] using columns) lo apart (by omega) (boundedPath_final p)
    (fun k hk=>by rw [preKeep _ (by omega)];exact pos k hk)
  have away (j : ℕ) (hj : 128≤j) (out : j<D ∨ D+d≤j) : u j=m j := (fr j (by omega) out).trans (preKeep j hj)
  have old (j : ℕ) (hj : 128≤j) (hi : j<259) := away j hj (.inl (by omega))
  let s:=Function.update u 210 ((D+d:ℕ):ℤ)
  have h0 : P.getD (pc+11) .halt=.arithmetic .add (.direct 31) (.constant 0) (.direct 210) := st ⟨0,by decide⟩
  have save : BoundedPath P ⟨pc+11,u⟩ ⟨pc+12,s⟩ 1 B := registerWrite_path h0 (congrArg some endD) (y:=0) rfl
    (by simp [arithmetic]) rfl (boundedPath_final cop) (by change D+d≤B;omega)
  have cnt : s 207=(n:ℤ) := by simpa [s] using (old 207 (by decide) (by decide)).trans rows
  obtain ⟨v,blank,zeros,preserve⟩ := stagedTransfer_run P (pc+12) (D+d) (D+d) n B ⟨210,210,207⟩ s true cl
    (by decide) (by decide) (by decide) (Function.update_self ..) (Function.update_self ..) cnt
    (by omega) (by omega) room room (.inl le_rfl) (boundedPath_final save)
  have vtail : v 210=((D+d:ℕ):ℤ) := (preserve 210 (by decide) (.inl (by omega))).trans (Function.update_self ..)
  have vreg (j : ℕ) (hj : 128≤j) (hi : j<259) (ne : j≠210) : v j=m j :=
    (preserve j hj (.inl (by omega))).trans ((Function.update_of_ne ne _ _).trans (old j hj hi))
  let v1:=Function.update v 211 ((D+d+i:ℕ):ℤ)
  let v2:=Function.update v1 (D+d+i) (1:ℤ)
  let z:=Function.update v2 206 ((D+d+n:ℕ):ℤ)
  have i0 : P.getD (pc+21) .halt=.arithmetic .add (.direct 210) (.direct 204) (.direct 211) := di ⟨0,by decide⟩
  have i1 : P.getD (pc+22) .halt=.arithmetic .add (.constant 1) (.constant 0) (.indirect 211) := di ⟨1,by decide⟩
  have i2 : P.getD (pc+23) .halt=.arithmetic .add (.direct 210) (.direct 207) (.direct 206) := di ⟨2,by decide⟩
  have adr : BoundedPath P ⟨pc+21,v⟩ ⟨pc+22,v1⟩ 1 B := registerWrite_path i0 (congrArg some vtail)
    (congrArg some ((vreg 204 (by decide) (by decide) (by decide)).trans idx)) (by simp [arithmetic]) rfl
    (boundedPath_final blank) (by change D+d+i≤B;omega)
  have mark : BoundedPath P ⟨pc+22,v1⟩ ⟨pc+23,v2⟩ 1 B := registerWrite_path i1 (x:=1) (y:=0) rfl rfl rfl
    (AKS.IntProgram.indirect_address (show v1 211=((D+d+i:ℕ):ℤ) from Function.update_self ..)) (boundedPath_final adr) (by change 1≤B;omega)
  have k210 : v2 210=((D+d:ℕ):ℤ) := by simpa [v2,v1,Function.update_of_ne (show 210≠D+d+i by omega)] using vtail
  have k207 : v2 207=(n:ℤ) := by simpa [v2,v1,Function.update_of_ne (show 207≠D+d+i by omega)] using (vreg 207 (by decide) (by decide) (by decide)).trans rows
  have adv : BoundedPath P ⟨pc+23,v2⟩ ⟨pc+24,z⟩ 1 B := registerWrite_path i2 (congrArg some k210) (congrArg some k207)
    (by simp [arithmetic]) rfl (boundedPath_final mark) room
  have zkeep (j : ℕ) (one : j≠206) (two : j≠D+d+i) (three : j≠211) : z j=v j :=
    (Function.update_of_ne one _ _).trans ((Function.update_of_ne two _ _).trans (Function.update_of_ne three _ _))
  refine ⟨z,boundedPath_mono (boundedPath_trans p (boundedPath_trans cop (boundedPath_trans save (boundedPath_trans blank (boundedPath_trans adr (boundedPath_trans mark adv)))))) (by simp [copySetup];omega),
    Function.update_self ..,?_,?_,?_⟩
  · intro j hj
    rw [zkeep _ (by omega) (by omega) (by omega),preserve _ (by omega) (.inl (by omega))]
    exact (Function.update_of_ne (by omega : D+j≠210) _ _).trans ((values j hj).trans (congrArg (fun e=>encodeBit (entryBit e)) (preKeep _ (by omega))))
  · intro k hk
    by_cases e : i=k
    · subst k;simp [z,v2,Function.update_of_ne (show D+d+i≠206 by omega),encodeBit]
    · rw [zkeep _ (by omega) (by omega) (by omega)]
      simpa [e,encodeBit] using zeros k hk
  · intro j hj n1 n2 n3 out
    exact (zkeep j n1 (by omega) n3).trans ((preserve j (by omega) (by omega)).trans
      ((Function.update_of_ne n2 _ _).trans (away _ (by omega) (by omega))))
end AntStatements.Ch15.SEFParityRows
