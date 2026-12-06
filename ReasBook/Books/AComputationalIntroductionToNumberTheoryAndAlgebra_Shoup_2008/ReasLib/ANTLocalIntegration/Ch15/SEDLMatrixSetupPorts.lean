/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCollectionState
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLMatrixOutput
import Mathlib.Tactic

/-! Recover the matrix ports from the two completed collector cursors. No
separate table descriptor is required at the elimination entry. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLElim.Control

def finishRegs : List ℕ := [232,234,239,243,244,245]
def matrixSetup : List Cmd :=
  [offset 232 220 1,offset 232 221 2,times 221 243 194,times 220 194 222,dec 234 222 237,
   dec 239 220 238,cp 221 234,cp 245 185,cp 243 186,put 240 0,put 241 1,put 242 260,
   Control.plus 242 186 216,Control.plus 216 186 184,Control.plus 184 186 219,Control.plus 219 186 233,
   Control.plus 233 186 193,Control.plus 193 186 192,Control.plus 192 186 182,Control.plus 182 186 183,
   cp 182 195,cp 192 218,cp 193 217,put 228 0]

def matrixPortsCode : Program := reload 0 finishRegs ++ tape matrixSetup

structure FinalPorts (m : Memory) (w k tab flags qAt : ℕ) : Prop where
  main : ProgramPorts m w (k+1) (k+2) tab flags
  source : m 244=(qAt:ℤ)
  one : m 216=(bank w 2:ℤ)
  zero : m 233=(bank w 8:ℤ)
  neg : m 217=(bank w 10:ℤ)
  col : m 228=0

theorem FinalPorts.keep {m z : Memory} {w k tab flags qAt : ℕ} (st : FinalPorts m w k tab flags qAt)
    (fr : ∀ j,128≤j → j<259 → z j=m j) : FinalPorts z w k tab flags qAt := by
  refine ⟨?_,(fr _ (by decide) (by decide)).trans st.source,(fr _ (by decide) (by decide)).trans st.one,
    (fr _ (by decide) (by decide)).trans st.zero,(fr _ (by decide) (by decide)).trans st.neg,
    (fr _ (by decide) (by decide)).trans st.col⟩
  constructor
  all_goals apply (fr _ (by decide) (by decide)).trans
  all_goals first | exact st.main.table | exact st.main.mask | exact st.main.height | exact st.main.length_
                  | exact st.main.step | exact st.main.negOut | exact st.main.negIn | exact st.main.outBackup
                  | exact st.main.neg | exact st.main.out | exact st.main.tmp | exact st.main.modulus
                  | exact st.main.width | exact st.main.stride | exact st.main.z | exact st.main.one | exact st.main.seed

theorem matrix_ports_run {P : Program} {pc w B H k tab flags qAt : ℕ} (m : Memory)
    (loc : Placed P pc matrixPortsCode) (anchor : m 258=(H:ℤ)) (desc : stopAt w≤H) (room : H+245≤B)
    (L : TableLayout w (k+1) (k+2) tab flags B)
    (count : m (H+232)=(k:ℤ)) (row : m (H+234)=(rowBase tab w (k+2) (k+1):ℤ))
    (flag : m (H+239)=((flags+(k+1):ℕ):ℤ)) (wide : m (H+243)=((2*w:ℕ):ℤ))
    (qPtr : m (H+244)=(qAt:ℤ)) (width : m (H+245)=(w:ℤ)) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+36,z⟩ 36 B ∧ FinalPorts z w k tab flags qAt ∧ ∀j,259≤j → z j=m j := by
  have split := placed_append (xs:=reload 0 finishRegs) loc
  have small (j : ℕ) (hj : j∈finishRegs) : j≤245 := by simp [finishRegs] at hj; omega
  obtain ⟨a,path,get,fr⟩ := reload_run finishRegs pc m split.1 anchor (by dsimp [stopAt] at desc; omega)
    (fun j hj=>by have := small j hj; omega) (fun j hj=>by have := small j hj; omega) safe
  have rc := (get 232 (by decide)).trans count
  have rd := (get 234 (by decide)).trans row
  have rf := (get 239 (by decide)).trans flag
  have rs := (get 243 (by decide)).trans wide
  have rq := (get 244 (by decide)).trans qPtr
  have rw' := (get 245 (by decide)).trans width
  let z := eval matrixSetup a
  have block := L.endRows
  have flagsB := L.endFlags
  have enough := L.width
  unfold beyond at block
  have adB : (k+2)*(2*w)≤(k+1)*((k+2)*(2*w)) := Nat.le_mul_of_pos_left _ (by omega)
  have colB : k+2≤(k+2)*(2*w) := Nat.le_mul_of_pos_right _ (by omega)
  have slim : k+2≤B ∧ (k+2)*(2*w)≤B ∧ (k+1)*((k+2)*(2*w))≤B ∧ tab≤B ∧ flags≤B ∧ 260+16*w≤B := by
    dsimp [stopAt] at desc
    omega
  have boundsZ := slim
  zify at boundsZ
  have positive2 : 0 ≤ ((k:ℤ)+2)*(2*(w:ℤ)) := by positivity
  have positive3 : 0 ≤ ((k:ℤ)+1)*(((k:ℤ)+2)*(2*(w:ℤ))) := by positivity
  have fit : Fits B matrixSetup a := by
    simp [matrixSetup,Fits,Cmd.apply,Cmd.value,Arg.read,Op.apply,Control.plus,offset,times,dec,cp,put,rc,rd,rf,rs,rw',rowBase]
    omega
  have run := execute P (pc+12) B a matrixSetup split.2 fit (boundedPath_final path)
  have ports : FinalPorts z w k tab flags qAt := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
    all_goals simp [z,matrixSetup,eval,Cmd.apply,Cmd.value,Arg.read,Op.apply,Control.plus,offset,times,dec,cp,put,
      rc,rd,rf,rs,rw',rq,rowBase,bank,CRT.BitRAM.regZero,CRT.BitRAM.regOne,CRT.BitRAM.regSeed]
    all_goals ring
  refine ⟨z,boundedPath_trans path run,ports,?_⟩
  intro j hj
  apply Eq.trans _ (fr j (by omega) (fun mem=>by have := small j mem; omega))
  apply ANTLocal.Ch15.SEDLElim.Control.frame
  intro op mem
  simp only [matrixSetup,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Control.plus,offset,times,dec,cp,put] <;> omega

end ANTLocal.Ch15.SEDLRowPack
