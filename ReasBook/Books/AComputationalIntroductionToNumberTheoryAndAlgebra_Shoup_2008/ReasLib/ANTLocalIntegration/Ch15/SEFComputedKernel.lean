/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSourceParitySolver
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFReductionChoice
import Mathlib.Tactic

/-! The embedded and standalone Gaussian solvers choose the same row,
regardless of where the matrix lives or what private data surround it. -/
@[expose] public section
noncomputable section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing

theorem computed_solver_run_range (P : Program) (pc B t f d w n : ℕ) (m : Memory)
    (original : ℕ → ℕ → Bool) (loc : Occurs P pc solver) (safe : StoreBound B m) (cfg : SolverConfig m t f d 0 w n)
    (data : MatrixData m t f w n original (fun _=>false)) (tl : 13 ≤ t) (fl : 13 ≤ f) (dim : d<n) (width : d+n ≤ w)
    (tc : t+w*n ≤ B) (fc : f+n ≤ B) (size : d ≤ B) (sep : t+w*n ≤ f ∨ f+n ≤ t) :
    ∃ (z : Memory) (addr : ℕ), BoundedPath P ⟨pc,m⟩ ⟨pc+39,z⟩ ((10+7*n+(10+6*w)*n)*d+4*n+4) B ∧ (∃ i<n,addr=t+d+w*i) ∧ z 3=(addr:ℤ) ∧
      (∀ k : Fin n, k∈computedSupport n d original ↔ z (addr+k.val)=1) ∧
      ∀ j, 13 ≤ j → (j<t ∨ t+w*n ≤ j) → (j<f ∨ f+n ≤ j) → z j=m j := by
  classical
  obtain ⟨u,a,marks,path,uc,result,hist,originalFrame⟩ :=
    elimination_run P pc B t f d 0 w n m original original (fun _=>false) (eliminationAt loc) safe cfg data .start
      tl fl (by omega) (by omega) tc fc size sep
  have openRow:=free_exists hist dim
  let i:=Nat.find openRow
  have hi : i<n := (Nat.find_spec openRow).1
  have blank : marks i=false := (Nat.find_spec openRow).2
  have previous (j : ℕ) (hj : j < i) : marks j=true := by
    have neg:=Nat.find_min openRow hj
    cases e : marks j with
    | false => exact (neg ⟨by omega,e⟩).elim
    | true => rfl
  have chosen:=computedSupport_first hist hi blank previous
  have seek : P.getD (pc+33) .halt=.arithmetic .add (.direct 10) (.direct 6) (.direct 3) := loc ⟨33,by decide⟩
  have flag : P.getD (pc+34) .halt=.arithmetic .add (.direct 11) (.constant 0) (.direct 9) := loc ⟨34,by decide⟩
  have rowCap : t+d+w*i ≤ B := by
    have h:=Nat.mul_le_mul_left w (show i+1 ≤ n from hi)
    rw [Nat.mul_succ] at h;omega
  let u1:=Function.update u 3 ((t+d:ℕ):ℤ)
  let u2:=Function.update u1 9 (f:ℤ)
  have setup : BoundedPath P ⟨pc+33,u⟩ ⟨pc+34,u1⟩ 1 B := registerWrite_path seek
    (congrArg some uc.rowBase) (congrArg some uc.col) (by simp [arithmetic]) rfl (boundedPath_final path) (by change t+d≤B;omega)
  have flags : u1 11=(f:ℤ) := by simpa [u1] using uc.flagBase
  have prep : BoundedPath P ⟨pc+34,u1⟩ ⟨pc+35,u2⟩ 1 B := registerWrite_path flag (congrArg some flags) (y:=0) rfl
    (by simp [arithmetic]) rfl (boundedPath_final setup) (by change f≤B;omega)
  have keep (j : ℕ) (n3 : j≠3) (n9 : j≠9) : u2 j=u j :=
    (Function.update_of_ne n9 _ _).trans (Function.update_of_ne n3 _ _)
  obtain ⟨z,read,atPtr,frame⟩ := readback P pc B (t+d) w f i u2 loc (boundedPath_final prep)
    (by simp [u2,u1]) ((keep _ (by decide) (by decide)).trans uc.width) (Function.update_self ..) fl
    (fun j hj => (keep _ (by omega) (by omega)).trans (by simpa [previous j hj,encodeBit] using result.flags j (by omega)))
    ((keep _ (by omega) (by omega)).trans (by simpa [blank,encodeBit] using result.flags i hi)) rowCap (by omega)
  refine ⟨z,t+d+w*i,boundedPath_mono (boundedPath_trans path (boundedPath_trans setup (boundedPath_trans prep read)))
    (by simp only [Nat.sub_zero];omega),⟨i,hi,rfl⟩,atPtr,?_,fun j hj ha hf=>(frame j (by omega) (by omega)).trans
      ((keep j (by omega) (by omega)).trans (originalFrame j hj ha hf))⟩
  intro k
  have hk:=k.isLt
  rw [chosen,Finset.mem_filter_univ,show t+d+w*i+k.val=t+w*i+(d+k.val) by omega,
    frame _ (by omega) (by omega),keep _ (by omega) (by omega),result.rows i hi (d+k.val) (by omega)]
  cases a i (d+k.val) <;> decide

theorem computed_solver_run (P : Program) (pc B t f d w n : ℕ) (m : Memory)
    (original : ℕ → ℕ → Bool) (loc : Occurs P pc solver) (safe : StoreBound B m) (cfg : SolverConfig m t f d 0 w n)
    (data : MatrixData m t f w n original (fun _=>false)) (tl : 13 ≤ t) (fl : 13 ≤ f) (dim : d<n) (width : d+n ≤ w)
    (tc : t+w*n ≤ B) (fc : f+n ≤ B) (size : d ≤ B) (sep : t+w*n ≤ f ∨ f+n ≤ t) :
    ∃ (z : Memory) (addr : ℕ), BoundedPath P ⟨pc,m⟩ ⟨pc+39,z⟩ ((10+7*n+(10+6*w)*n)*d+4*n+4) B ∧ z 3=(addr:ℤ) ∧
      (∀ k : Fin n, k∈computedSupport n d original ↔ z (addr+k.val)=1) ∧
      ∀ j, 13 ≤ j → (j<t ∨ t+w*n ≤ j) → (j<f ∨ f+n ≤ j) → z j=m j := by
  obtain ⟨z,addr,path,_,ptr,chosen,frame⟩:=computed_solver_run_range P pc B t f d w n m original loc safe cfg data tl fl dim width tc fc size sep
  exact ⟨z,addr,path,ptr,chosen,frame⟩

theorem computed_eq_selected {n d : ℕ} (dim : d<n) (entries : Fin n → Fin d → ℤ) :
    computedSupport n d (augmented entries)=selectedSupport dim entries := by
  obtain ⟨cfg,data,safe⟩ := inputs entries
  obtain ⟨z,addr,path,ptr,bits,_⟩ := computed_solver_run (solverCode 0) 0 (capacity n d) 16 (flagsBase n d) d
    (d+n) n (prepared entries) (augmented entries) own safe cfg data (by decide) (by dsimp [flagsBase,matrixBase];omega)
    dim le_rfl (by dsimp [capacity,flagsBase,matrixBase];omega) (by dsimp [capacity];omega)
    (by dsimp [capacity];omega) (.inl le_rfl)
  exact machineSupport_unique ⟨z,addr,path,ptr,bits⟩ (selectedSupport_spec dim entries).1

end AntStatements.Ch15.SEFParityRows
