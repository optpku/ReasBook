/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPivotSearch
import Mathlib.Tactic

/-! Column-major control for the integer RAM Gaussian solver. Registers
10–12 contain the start of the augmented matrix, mark vector, and number
of parity columns. Register 6 is the next parity column. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing

def eliminationCode (pc : ℕ) : Program :=
  [.branch .ge (.direct 6) (.direct 12) (pc+33),
   .arithmetic .add (.direct 10) (.constant 0) (.direct 3),
   .arithmetic .add (.direct 11) (.constant 0) (.direct 9)] ++
    pivotCode (pc+3) ++
    [.branch .eq (.direct 5) (.constant 0) (pc+31),
     .arithmetic .add (.direct 10) (.constant 0) (.direct 3)] ++
    sweepCode (pc+16) ++
    [.arithmetic .add (.direct 6) (.constant 1) (.direct 6),
     .branch .eq (.constant 0) (.constant 0) pc]

def elimination : Block := ⟨33, fun pc => (eliminationCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

private theorem searchAt {P : Program} {pc : ℕ} (loc : Occurs P pc elimination) :
    Occurs P (pc+3) pivotSearch := by
  intro i
  have b : i.val<11 := i.isLt
  have h := loc (⟨3+i.val,by change 3+i.val<33; omega⟩ : Fin elimination.length)
  rw [show pc+3+i.val=pc+(3+i.val) by omega];convert h using 1;fin_cases i <;> rfl

private theorem sweepAt {P : Program} {pc : ℕ} (loc : Occurs P pc elimination) :
    Occurs P (pc+16) sweep := by
  intro i
  have b : i.val<15 := i.isLt
  have h := loc (⟨16+i.val,by change 16+i.val<33; omega⟩ : Fin elimination.length)
  rw [show pc+16+i.val=pc+(16+i.val) by omega];convert h using 1;fin_cases i <;> rfl

structure SolverConfig (m : Memory) (t f d c w n : ℕ) : Prop where
  finish : m 4=((t+w*n:ℕ):ℤ)
  col : m 6=(c:ℤ)
  width : m 8=(w:ℤ)
  rowBase : m 10=(t:ℤ)
  flagBase : m 11=(f:ℤ)
  dimension : m 12=(d:ℤ)

structure MatrixData (m : Memory) (t f w n : ℕ) (a : ℕ → ℕ → Bool) (marks : ℕ → Bool) : Prop where
  rows : ∀ i<n, ∀ j<w, m (t+w*i+j)=encodeBit (a i j)
  flags : ∀ i<n, m (f+i)=encodeBit (marks i)

def updatedRows (n c r : ℕ) (a : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if r<n then (if i=r ∨ a i c=false then a i j else a i j ^^ a r j) else a i j

def updatedMarks (r : ℕ) (marks : ℕ → Bool) (i : ℕ) : Bool := if i=r then true else marks i

structure PivotChoice (n c r : ℕ) (a : ℕ → ℕ → Bool) (marks : ℕ → Bool) : Prop where
  bound : r ≤ n
  earlier : ∀ i<r, marks i=true ∨ a i c=false
  usable : r<n → marks r=false ∧ a r c=true

private theorem SolverConfig.frame {m z : Memory} {t f d c w n : ℕ} (cfg : SolverConfig m t f d c w n)
    (fr : ∀ j, j ∈ [4,6,8,10,11,12] → z j=m j) : SolverConfig z t f d c w n :=
  ⟨(fr _ (by simp)).trans cfg.finish,(fr _ (by simp)).trans cfg.col,(fr _ (by simp)).trans cfg.width,
   (fr _ (by simp)).trans cfg.rowBase,(fr _ (by simp)).trans cfg.flagBase,(fr _ (by simp)).trans cfg.dimension⟩

private theorem preserveConfig {m z : Memory} {t f d c w n : ℕ} (cfg : SolverConfig m t f d c w n)
    (fl : 13 ≤ f) (fr : ∀ j, j ≠ 3 → j ≠ 5 → j ≠ 7 → j ≠ 9 → j<f → z j=m j) :
    SolverConfig z t f d c w n := by
  apply cfg.frame
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> apply fr <;> omega

private theorem matrixColumn (P : Program) (pc B t f d c w n : ℕ) (m : Memory)
    (a : ℕ → ℕ → Bool) (marks : ℕ → Bool) (loc : Occurs P pc elimination) (safe : StoreBound B m)
    (cfg : SolverConfig m t f d c w n) (data : MatrixData m t f w n a marks)
    (tl : 13 ≤ t) (fl : 13 ≤ f) (cw : c<w) (tc : t+w*n ≤ B) (fc : f+n ≤ B)
    (separate : t+w*n ≤ f ∨ f+n ≤ t) :
    ∃ z r, BoundedPath P ⟨pc+1,m⟩ ⟨pc+31,z⟩ (7*n+6+(10+6*w)*n+1) B ∧
      SolverConfig z t f d c w n ∧ PivotChoice n c r a marks ∧
      MatrixData z t f w n (updatedRows n c r a) (updatedMarks r marks) ∧
      ∀ j, 13 ≤ j → (j<t ∨ t+w*n ≤ j) → (j<f ∨ f+n ≤ j) → z j=m j := by
  have i1 : P.getD (pc+1) .halt=.arithmetic .add (.direct 10) (.constant 0) (.direct 3) := loc ⟨1,by decide⟩
  have i2 : P.getD (pc+2) .halt=.arithmetic .add (.direct 11) (.constant 0) (.direct 9) := loc ⟨2,by decide⟩
  have i14 : P.getD (pc+14) .halt=.branch .eq (.direct 5) (.constant 0) (pc+31) := loc ⟨14,by decide⟩
  have i15 : P.getD (pc+15) .halt=.arithmetic .add (.direct 10) (.constant 0) (.direct 3) := loc ⟨15,by decide⟩
  let u := Function.update m 3 (t:ℤ)
  let v := Function.update u 9 (f:ℤ)
  have p1 : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,u⟩ 1 B :=
    registerWrite_path i1 (congrArg some cfg.rowBase) (y:=0) rfl (by simp [arithmetic]) rfl safe
      (cfg.rowBase ▸ safe 10)
  have uf : u 11=(f:ℤ) := by simpa [u] using cfg.flagBase
  have p2 : BoundedPath P ⟨pc+2,u⟩ ⟨pc+3,v⟩ 1 B :=
    registerWrite_path i2 (congrArg some uf) (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final p1)
      (cfg.flagBase ▸ safe 11)
  have initial (j : ℕ) (o3 : j ≠ 3) (o9 : j ≠ 9) : v j=m j :=
    (Function.update_of_ne o9 _ _).trans (Function.update_of_ne o3 _ _)
  have sc : Scan v t (t+w*n) c w f :=
    ⟨by simp [v,u],(initial _ (by decide) (by decide)).trans cfg.finish,(initial _ (by decide) (by decide)).trans cfg.col,
     (initial _ (by decide) (by decide)).trans cfg.width,Function.update_self ..⟩
  obtain ⟨found,r,search,limit,early,usable,ptr,flags,frame⟩ :=
    pivotSearch_run P (pc+3) B t c w f n v (searchAt loc) (boundedPath_final p2) sc (by omega) (by omega)
      cw tc fc separate marks (fun i => a i c)
      (fun i hi => (initial _ (by omega) (by omega)).trans (data.flags i hi))
      (fun i hi => (initial _ (by omega) (by omega)).trans (data.rows i hi c cw))
  have kept (j : ℕ) (o3 : j ≠ 3) (o5 : j ≠ 5) (o7 : j ≠ 7) (o9 : j ≠ 9) (outside : j<f ∨ f+n ≤ j) :
      found j=m j := (frame j o3 o5 o7 o9 outside).trans (initial j o3 o9)
  have fcg := preserveConfig cfg fl (fun j h3 h5 h7 h9 small => kept j h3 h5 h7 h9 (Or.inl small))
  have noFlags (i j : ℕ) (hi : i<n) (hj : j<w) : t+w*i+j<f ∨ f+n ≤ t+w*i+j := by
    have eq : w*(i+1)=w*i+w := Nat.mul_succ _ _
    have bound := Nat.mul_le_mul_left w (show i+1 ≤ n from hi)
    omega
  have rowOK (i j : ℕ) (hi : i<n) (hj : j<w) : found (t+w*i+j)=encodeBit (a i j) :=
    (kept _ (by omega) (by omega) (by omega) (by omega) (noFlags i j hi hj)).trans (data.rows i hi j hj)
  have startPath := boundedPath_trans p1 (boundedPath_trans p2 search)
  have which : PivotChoice n c r a marks := ⟨limit,early,usable⟩
  by_cases existsRow : r<n
  · have fp : found 5=((t+w*r:ℕ):ℤ) := by simpa [existsRow] using ptr
    have choose : step P ⟨pc+14,found⟩=some ⟨pc+15,found⟩ := by
      unfold step;rw [i14];simp [ANTLocal.IntRAM.read,comparison,fp];omega
    let v' := Function.update found 3 (t:ℤ)
    have reset : BoundedPath P ⟨pc+15,found⟩ ⟨pc+16,v'⟩ 1 B := registerWrite_path i15
      (congrArg some fcg.rowBase) (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final startPath)
      (cfg.rowBase ▸ safe 10)
    have v'keep (j : ℕ) (ne : j ≠ 3) : v' j=found j := Function.update_of_ne ne _ _
    have ctrl : Controls v' t (t+w*n) (t+w*r) c w :=
      ⟨Function.update_self ..,(v'keep _ (by decide)).trans fcg.finish,(v'keep _ (by decide)).trans fp,
       (v'keep _ (by decide)).trans fcg.col,(v'keep _ (by decide)).trans fcg.width⟩
    have dsep (i : ℕ) (hi : i<n) : t+w*i=t+w*r ∨ t+w*i+w ≤ t+w*r ∨ t+w*r+w ≤ t+w*i := by
      rcases lt_trichotomy i r with h|rfl|h
      · have hh := Nat.mul_le_mul_left w (show i+1 ≤ r from h)
        rw [Nat.mul_succ] at hh; omega
      · exact Or.inl rfl
      · have hh := Nat.mul_le_mul_left w (show r+1 ≤ i from h)
        rw [Nat.mul_succ] at hh; omega
    have prCost : t+w*r+w ≤ B := by
      have hh := Nat.mul_le_mul_left w (show r+1 ≤ n from existsRow)
      rw [Nat.mul_succ] at hh;omega
    obtain ⟨z,swept,last,result,keep⟩ := sweep_run P (pc+16) B t (t+w*r) c w n v' (sweepAt loc) (boundedPath_final reset)
      ctrl (by omega) (by omega) cw tc prCost dsep a (a r)
      (fun i hi j hj => (v'keep _ (by omega)).trans (rowOK i j hi hj))
      (fun j hj => (v'keep _ (by omega)).trans (rowOK r j existsRow hj))
    have rest := boundedPath_trans (unchangedStep choose (boundedPath_final startPath)) (boundedPath_trans reset swept)
    have high (j : ℕ) (nj : 9 ≤ j) (off : j<t ∨ t+w*n ≤ j) : z j=found j := (keep j nj off).trans (v'keep j (by omega))
    have identity (i : ℕ) : t+w*i=t+w*r ↔ i=r := by
      constructor
      · intro e
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0<w) (Nat.add_left_cancel e)
      · exact fun e => e ▸ rfl
    refine ⟨z,r,boundedPath_mono (boundedPath_trans startPath rest) (by omega),
      ⟨last.finish,last.col,last.width,(high _ (by decide) (.inl (by omega))).trans fcg.rowBase,
       (high _ (by decide) (.inl (by omega))).trans fcg.flagBase,(high _ (by decide) (.inl (by omega))).trans fcg.dimension⟩,
      which,⟨?_,?_⟩,?_⟩
    · intro i hi j hj
      simpa only [updatedRows,eliminated,if_pos existsRow,identity] using result i hi j hj
    · intro i hi
      exact (high _ (by omega) (by omega)).trans (flags i hi)
    · intro j hj hm hf
      exact (high _ (by omega) hm).trans (kept _ (by omega) (by omega) (by omega) (by omega) hf)
  · have fp : found 5=0 := by simpa [existsRow] using ptr
    have skip : step P ⟨pc+14,found⟩=some ⟨pc+31,found⟩ := by
      unfold step;rw [i14];simp [ANTLocal.IntRAM.read,comparison,fp]
    refine ⟨found,r,boundedPath_mono (boundedPath_trans startPath (unchangedStep skip (boundedPath_final startPath))) (by omega),
      fcg,which,⟨?_,flags⟩,?_⟩
    · intro i hi j hj;simpa [updatedRows,existsRow] using rowOK i j hi hj
    · intro j hj _ hf;exact kept _ (by omega) (by omega) (by omega) (by omega) hf

/-- Forward transcript of the column choices. A sentinel r=n means no
eligible pivot existed in that column. -/
inductive Reduction (n : ℕ) (initial : ℕ → ℕ → Bool) : ℕ → (ℕ → ℕ → Bool) → (ℕ → Bool) → Prop where
  | start : Reduction n initial 0 initial (fun _ => false)
  | next {c r : ℕ} {a marks} : Reduction n initial c a marks → PivotChoice n c r a marks →
      Reduction n initial (c+1) (updatedRows n c r a) (updatedMarks r marks)

/-- The same physically executed code searches and eliminates all parity
columns, while updating the augmented witness columns. -/
theorem elimination_run (P : Program) (pc B t f d c w n : ℕ) (m : Memory)
    (initial a : ℕ → ℕ → Bool) (marks : ℕ → Bool) (loc : Occurs P pc elimination) (safe : StoreBound B m)
    (cfg : SolverConfig m t f d c w n) (data : MatrixData m t f w n a marks)
    (history : Reduction n initial c a marks) (tl : 13 ≤ t) (fl : 13 ≤ f) (cd : c ≤ d) (dw : d ≤ w)
    (tc : t+w*n ≤ B) (fc : f+n ≤ B) (dimension : d ≤ B)
    (separate : t+w*n ≤ f ∨ f+n ≤ t) :
    ∃ z a' marks', BoundedPath P ⟨pc,m⟩ ⟨pc+33,z⟩ ((10+7*n+(10+6*w)*n)*(d-c)+1) B ∧
      SolverConfig z t f d d w n ∧ MatrixData z t f w n a' marks' ∧ Reduction n initial d a' marks' ∧
      ∀ j, 13 ≤ j → (j<t ∨ t+w*n ≤ j) → (j<f ∨ f+n ≤ j) → z j=m j := by
  have i0 : P.getD pc .halt=.branch .ge (.direct 6) (.direct 12) (pc+33) := loc ⟨0,by decide⟩
  have i31 : P.getD (pc+31) .halt=.arithmetic .add (.direct 6) (.constant 1) (.direct 6) := loc ⟨31,by decide⟩
  have i32 : P.getD (pc+32) .halt=.branch .eq (.constant 0) (.constant 0) pc := loc ⟨32,by decide⟩
  generalize eq : d-c = k
  induction k generalizing c m a marks with
  | zero =>
    have same : c=d := by omega
    subst c
    have st : step P ⟨pc,m⟩=some ⟨pc+33,m⟩ := by unfold step;rw [i0];simp [ANTLocal.IntRAM.read,comparison,cfg.col,cfg.dimension]
    exact ⟨m,a,marks,by simpa using unchangedStep st safe,cfg,data,history,fun _ _ _ _ => rfl⟩
  | succ k ih =>
    have room : c<d := by omega
    have st : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
      unfold step;rw [i0];simp [ANTLocal.IntRAM.read,comparison,cfg.col,cfg.dimension,not_le.mpr room]
    obtain ⟨u,r,path,uc,choice,ud,uf⟩ := matrixColumn P pc B t f d c w n m a marks loc safe cfg data tl fl
      (by omega) tc fc separate
    let v:=Function.update u 6 ((c+1:ℕ):ℤ)
    have increment : BoundedPath P ⟨pc+31,u⟩ ⟨pc+32,v⟩ 1 B := registerWrite_path i31
      (congrArg some uc.col) (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final path)
      (show ((c+1:ℕ):ℤ).natAbs ≤ B by change c+1 ≤ B;omega)
    have back : step P ⟨pc+32,v⟩=some ⟨pc,v⟩ := by unfold step;rw [i32];rfl
    have head := boundedPath_trans (unchangedStep st safe) (boundedPath_trans path (boundedPath_trans increment
      (unchangedStep back (boundedPath_final increment))))
    have fr (j : ℕ) (ne : j ≠ 6) : v j=u j := Function.update_of_ne ne _ _
    have vc : SolverConfig v t f d (c+1) w n :=
      ⟨(fr _ (by decide)).trans uc.finish,Function.update_self ..,(fr _ (by decide)).trans uc.width,
       (fr _ (by decide)).trans uc.rowBase,(fr _ (by decide)).trans uc.flagBase,(fr _ (by decide)).trans uc.dimension⟩
    have vd : MatrixData v t f w n (updatedRows n c r a) (updatedMarks r marks) :=
      ⟨fun i hi j hj => (fr _ (by omega)).trans (ud.rows i hi j hj),fun i hi => (fr _ (by omega)).trans (ud.flags i hi)⟩
    obtain ⟨z,az,mz,tail,zc,zd,zh,zf⟩ := ih (c+1) v _ _ (boundedPath_final head) vc vd
      (.next history choice) (by omega) (by omega)
    exact ⟨z,az,mz,boundedPath_mono (boundedPath_trans head tail) (by rw [Nat.mul_succ];omega),zc,zd,zh,
      fun j hj ho hq => (zf j hj ho hq).trans ((fr j (by omega)).trans (uf j hj ho hq))⟩

end AntStatements.Ch15.SEFParityRows
