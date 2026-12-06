/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParityKernel
import Mathlib.Tactic

/-! Complete SEF parity solver and physical witness readback. Register 3
returns a pointer to the first coefficient bit of an actual dependency
of the source integer relation vectors. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open scoped BigOperators

def solverCode (pc : ℕ) : Program := eliminationCode pc ++
  [.arithmetic .add (.direct 10) (.direct 6) (.direct 3),
   .arithmetic .add (.direct 11) (.constant 0) (.direct 9),
   .branch .eq (.indirect 9) (.constant 0) (pc+39),
   .arithmetic .add (.direct 3) (.direct 8) (.direct 3),
   .arithmetic .add (.direct 9) (.constant 1) (.direct 9),
   .branch .eq (.constant 0) (.constant 0) (pc+35)]

def solver : Block := ⟨39,fun pc => (solverCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

theorem eliminationAt {P : Program} {pc : ℕ} (loc : Occurs P pc solver) :
    Occurs P pc elimination := by
  intro i
  have b : i.val<33 := i.isLt
  have h := loc ⟨i.val,by change i.val<39;omega⟩
  convert h using 1
  fin_cases i <;> rfl

theorem readback (P : Program) (pc B ptr w f i : ℕ) (m : Memory)
    (loc : Occurs P pc solver) (safe : StoreBound B m) (row : m 3=(ptr:ℤ)) (width : m 8=(w:ℤ))
    (flags : m 9=(f:ℤ)) (fl : 13 ≤ f)
    (one : ∀ j < i, m (f+j)=1) (zero : m (f+i)=0) (rc : ptr+w*i ≤ B) (fc : f+i ≤ B) :
    ∃ z, BoundedPath P ⟨pc+35,m⟩ ⟨pc+39,z⟩ (4*i+1) B ∧ z 3=((ptr+w*i:ℕ):ℤ) ∧
      ∀ j, j ≠ 3 → j ≠ 9 → z j=m j := by
  have i35 : P.getD (pc+35) .halt=.branch .eq (.indirect 9) (.constant 0) (pc+39) := loc ⟨35,by decide⟩
  have i36 : P.getD (pc+36) .halt=.arithmetic .add (.direct 3) (.direct 8) (.direct 3) := loc ⟨36,by decide⟩
  have i37 : P.getD (pc+37) .halt=.arithmetic .add (.direct 9) (.constant 1) (.direct 9) := loc ⟨37,by decide⟩
  have i38 : P.getD (pc+38) .halt=.branch .eq (.constant 0) (.constant 0) (pc+35) := loc ⟨38,by decide⟩
  induction i generalizing ptr f m with
  | zero =>
    have halt : step P ⟨pc+35,m⟩=some ⟨pc+39,m⟩ := by
      unfold step;rw [i35];simp [ANTLocal.IntRAM.read,comparison,flags,show m f=0 by simpa using zero]
    exact ⟨m,by simpa using unchangedStep halt safe,by simpa using row,fun _ _ _ => rfl⟩
  | succ i ih =>
    have progress : step P ⟨pc+35,m⟩=some ⟨pc+36,m⟩ := by
      unfold step;rw [i35];simp [ANTLocal.IntRAM.read,comparison,flags,show m f=1 by simpa using one 0 (by omega)]
    let u:=Function.update m 3 ((ptr+w:ℕ):ℤ)
    let v:=Function.update u 9 ((f+1:ℕ):ℤ)
    have eq : ptr+w+w*i=ptr+w*(i+1) := by ring
    have ra : BoundedPath P ⟨pc+36,m⟩ ⟨pc+37,u⟩ 1 B := registerWrite_path i36
      (congrArg some row) (congrArg some width) (by simp [arithmetic]) rfl safe
      (show ((ptr+w:ℕ):ℤ).natAbs ≤ B by change ptr+w ≤ B;omega)
    have rf : u 9=(f:ℤ) := by simpa [u] using flags
    have fa : BoundedPath P ⟨pc+37,u⟩ ⟨pc+38,v⟩ 1 B := registerWrite_path i37
      (congrArg some rf) (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final ra)
      (show ((f+1:ℕ):ℤ).natAbs ≤ B by change f+1 ≤ B;omega)
    have back : step P ⟨pc+38,v⟩=some ⟨pc+35,v⟩ := by unfold step;rw [i38];rfl
    have head := boundedPath_trans (unchangedStep progress safe) (boundedPath_trans ra
      (boundedPath_trans fa (unchangedStep back (boundedPath_final fa))))
    have keep (j : ℕ) (o3 : j ≠ 3) (o9 : j ≠ 9) : v j=m j :=
      (Function.update_of_ne o9 _ _).trans (Function.update_of_ne o3 _ _)
    obtain ⟨z,path,out,frame⟩ := ih (ptr+w) (f+1) v (boundedPath_final head) (by simp [v,u])
      ((keep _ (by decide) (by decide)).trans width) (Function.update_self ..) (by omega)
      (fun j hj => by rw [keep _ (by omega) (by omega),show f+1+j=f+(j+1) by omega];exact one _ (by omega))
      (by rw [keep _ (by omega) (by omega),show f+1+i=f+(i+1) by omega];exact zero)
      (eq ▸ rc) (by omega)
    exact ⟨z,boundedPath_mono (boundedPath_trans head path) (by omega),by simpa only [eq] using out,
      fun j h3 h9 => (frame j h3 h9).trans (keep j h3 h9)⟩

/-- Exact integer-RAM solver for an augmented binary matrix, including
selection and return of the witness row. Only initialized RAM cells and
fixed finite instructions are used to produce the witness. -/
theorem solver_run (P : Program) (pc B t f d w n : ℕ) (m : Memory)
    (original : ℕ → ℕ → Bool) (entries : Fin n → Fin d → ℤ)
    (loc : Occurs P pc solver) (safe : StoreBound B m) (cfg : SolverConfig m t f d 0 w n)
    (data : MatrixData m t f w n original (fun _ => false))
    (identity : ∀ i<n, ∀ j<n, original i (d+j)=decide (i=j))
    (parity : ∀ i : Fin n, ∀ j : Fin d, modTwo (original i.val j.val)=(entries i j : ZMod 2))
    (tl : 13 ≤ t) (fl : 13 ≤ f) (dim : d<n) (width : d+n ≤ w)
    (tc : t+w*n ≤ B) (fc : f+n ≤ B) (size : d ≤ B) (separate : t+w*n ≤ f ∨ f+n ≤ t) :
    ∃ (z : Memory) (address : ℕ) (J : Finset (Fin n)),
      BoundedPath P ⟨pc,m⟩ ⟨pc+39,z⟩ ((10+7*n+(10+6*w)*n)*d+4*n+4) B ∧
      z 3=(address:ℤ) ∧ J.Nonempty ∧ (∀ k : Fin n, k∈J ↔ z (address+k.val)=1) ∧
      (∀ j : Fin d, Even (∑ k ∈ J, entries k j)) ∧
      ∀ j, 13 ≤ j → (j<t ∨ t+w*n ≤ j) → (j<f ∨ f+n ≤ j) → z j=m j := by
  obtain ⟨u,i,J,path,uc,zero,previous,mem,bits,even,originalFrame⟩ :=
    kernel_in_memory P pc B t f d w n m original entries (eliminationAt loc) safe cfg data identity parity
      tl fl dim width tc fc size separate
  have i33 : P.getD (pc+33) .halt=.arithmetic .add (.direct 10) (.direct 6) (.direct 3) := loc ⟨33,by decide⟩
  have i34 : P.getD (pc+34) .halt=.arithmetic .add (.direct 11) (.constant 0) (.direct 9) := loc ⟨34,by decide⟩
  have rowCap : t+d+w*i.val ≤ B := by
    have h := Nat.mul_le_mul_left w (show i.val+1 ≤ n from i.isLt)
    rw [Nat.mul_succ] at h;omega
  let u1:=Function.update u 3 ((t+d:ℕ):ℤ)
  let u2:=Function.update u1 9 (f:ℤ)
  have setup : BoundedPath P ⟨pc+33,u⟩ ⟨pc+34,u1⟩ 1 B := registerWrite_path i33
    (congrArg some uc.rowBase) (congrArg some uc.col) (by simp [arithmetic]) rfl (boundedPath_final path)
    (show ((t+d:ℕ):ℤ).natAbs ≤ B by change t+d ≤ B;omega)
  have flags : u1 11=(f:ℤ) := by simpa [u1] using uc.flagBase
  have prep : BoundedPath P ⟨pc+34,u1⟩ ⟨pc+35,u2⟩ 1 B := registerWrite_path i34
    (congrArg some flags) (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final setup) (by change f ≤ B;omega)
  have keep (j : ℕ) (n3 : j ≠ 3) (n9 : j ≠ 9) : u2 j=u j :=
    (Function.update_of_ne n9 _ _).trans (Function.update_of_ne n3 _ _)
  obtain ⟨z,read,atPtr,frame⟩ := readback P pc B (t+d) w f i.val u2 loc (boundedPath_final prep)
    (by simp [u2,u1]) ((keep _ (by decide) (by decide)).trans uc.width) (Function.update_self ..)
    fl (fun j hj => (keep _ (by omega) (by omega)).trans (previous j hj))
    ((keep _ (by omega) (by omega)).trans zero) rowCap (by have := i.isLt;omega)
  refine ⟨z,t+d+w*i.val,J,boundedPath_mono (boundedPath_trans path (boundedPath_trans setup (boundedPath_trans prep read)))
    (by have := i.isLt;omega),atPtr,⟨i,mem⟩,?_,even,fun j hj ha hf => (frame j (by omega) (by omega)).trans
      ((keep j (by omega) (by omega)).trans (originalFrame j hj ha hf))⟩
  intro k
  have eq : t+d+w*i.val+k.val=t+w*i.val+(d+k.val) := by omega
  rw [eq,frame _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact bits k

end AntStatements.Ch15.SEFParityRows
