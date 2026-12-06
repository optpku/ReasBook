/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLKernelSelection
import Mathlib.Tactic

/-! Locate both sampled sums and branch on the full binary denominator. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.PowerRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety CRT.BitRAM
open ANT.Ch4.InverseMachine (boundedPath_final)
open Control

def denominatorControls : List Cmd :=
  [Control.plus 215 186 211,dec 193 186 212,cp 185 cmpRemaining]

def denominatorGate (pc fail success : ℕ) : Program :=
  tape (rowAddressCommands .target) ++ (tape denominatorControls ++
    compareCode (pc+7) 211 212 success fail success)

theorem denominator_gate_run {P : Program} {pc fail success q w B n d tab flags : ℕ} [Fact q.Prime]
    {s : Rows (ZMod q) n d} {u v : Fin n → ZMod q} (i : Fin n) (m : Memory)
    (loc : Placed P pc (denominatorGate pc fail success)) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (st : MatrixState m w tab flags d s u v) (idx : m 226 = (i.val:ℤ)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if column s v i=0 then fail else success,z⟩ (8+7*w) B ∧
      MatrixState z w tab flags d s u v ∧ z 215=(entry tab w (d+2) i d:ℤ) ∧
      z 211=(entry tab w (d+2) i (d+1):ℤ) := by
  let aU := entry tab w (d+2) i d
  let aV := entry tab w (d+2) i (d+1)
  have pieces := placed_append (xs:=tape (rowAddressCommands .target)) loc
  have more := pieces.2
  rw [show (tape (rowAddressCommands .target)).length=4 by rfl] at more
  have subs := placed_append (xs:=tape denominatorControls) more
  obtain ⟨a,r1,_,ptr,fr⟩ := row_addresses .target pieces.1 L st.ports idx st.col i.isLt (by omega) safe
  have post := st.frame L ((fr _ (by decide) (by decide)).trans st.col)
    (fun j hj => fr j (by simp [portIds] at hj; change j≠232; omega) (by simp [portIds] at hj; change j≠215; omega))
    (fun j hj => fr j (by change j≠232; omega) (by change j≠215; omega))
  have width := L.width
  have cap := L.endFlags
  have top := L.low
  have span := entry_room L i.isLt (show d+1<d+2 by omega)
  change aV+2*w≤flags at span
  have above : stopAt w≤aV := entry_high L i (d+1)
  have shift : aU+2*w=aV := by unfold aU aV entry colAddr; ring
  have nul : (bank w 10:ℤ)-((2*w:ℕ):ℤ)=(bank w 8:ℤ) := by simp [bank]; omega
  let b := eval denominatorControls a
  have bp : a 215 = (aU:ℤ) := ptr
  have fitC : Fits B denominatorControls a := by
    simp [denominatorControls,Fits,Cmd.apply,Cmd.value,Control.plus,dec,cp,Arg.read,Op.apply,bp,
      post.ports.stride,post.ports.negIn,post.ports.width]
    push_cast at nul
    rw [nul]
    change aU+2*w≤B ∧ bank w 8≤B ∧ w≤B
    unfold bank stopAt at *
    omega
  have ran := execute P (pc+4) B a denominatorControls subs.1 fitC (boundedPath_final r1)
  have coords : b 211=(aV:ℤ) ∧ b 212=(bank w 8:ℤ) ∧ b cmpRemaining=(w:ℤ) := by
    push_cast at nul
    simp [b,denominatorControls,eval,Cmd.apply,Cmd.value,Control.plus,dec,cp,Arg.read,Op.apply,bp,
      post.ports.stride,post.ports.negIn,post.ports.width,cmpRemaining,nul,←shift]
  have stable (j : ℕ) (x : j≠211) (y : j≠212) (z : j≠cmpRemaining) : b j=a j := by
    apply Control.frame
    intro cmd mem
    simp only [denominatorControls,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> first | exact x | exact y | exact z
  have bm := post.frame L ((stable _ (by decide) (by decide) (by decide)).trans post.col)
    (fun j hj => stable j (by simp [portIds] at hj; omega) (by simp [portIds] at hj; omega)
      (by simp [portIds] at hj; unfold cmpRemaining; omega))
    (fun j hj => stable j (by omega) (by omega) (by unfold cmpRemaining; omega))
  have rhs : NaturalWord b aV (2*w) (column s v i).val := by
    simpa [aV,payload] using bm.table.row i (d+1) (by omega)
  have word := rhs.fit_narrow (by omega : w≤2*w) ((ZMod.val_lt _).trans_le (by omega : q≤2^w))
  have hi := entry_high L i (d+1)
  have cmp := subs.2
  rw [show (tape denominatorControls).length=3 by rfl, Nat.add_assoc] at cmp
  obtain ⟨z,comp,keep⟩ := compare_words_run P (pc+7) 211 212 aV (bank w 8) w (column s v i).val 0 B
    success fail success b cmp (by unfold stopAt at hi; exact (show 259≤stopAt w by unfold stopAt; omega).trans hi)
    (by unfold bank; omega) (by omega) (by unfold bank stopAt at *; omega)
    (by decide) (by decide) coords.1 coords.2.1 coords.2.2 word bm.constants.zeroWord (boundedPath_final ran)
  have zm := bm.frame L ((keep _ (by decide) (by decide) (by decide)).trans bm.col)
    (fun j hj => keep j (by simp [portIds] at hj; unfold cmpRemaining; omega)
      (by simp [portIds] at hj; unfold cmpA; omega) (by simp [portIds] at hj; unfold cmpB; omega))
    (fun j hj => keep j (by unfold cmpRemaining; omega) (by unfold cmpA; omega) (by unfold cmpB; omega))
  simp only [Nat.not_lt_zero,if_false,ZMod.val_eq_zero] at comp
  exact ⟨z,boundedPath_mono (boundedPath_trans r1 (boundedPath_trans ran comp))
    (by change 4+(3+(1+7*w))≤8+7*w; omega),zm,
    (keep _ (by decide) (by decide) (by decide)).trans ((stable _ (by decide) (by decide) (by decide)).trans bp),
    (keep _ (by decide) (by decide) (by decide)).trans coords.1⟩

end ANTLocal.Ch15.SEDLElim
