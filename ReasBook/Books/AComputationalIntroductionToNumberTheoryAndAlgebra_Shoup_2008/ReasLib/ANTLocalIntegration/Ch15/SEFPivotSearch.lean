/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParitySweep
import Mathlib.Tactic

/-! Mark the first unused row with a one in the current SEF parity
column. The mark vector occupies one physically separate cell per row. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing

def pivotCode (pc : ℕ) : Program :=
  [.branch .ge (.direct 3) (.direct 4) (pc+10),
   .branch .ne (.indirect 9) (.constant 0) (pc+7),
   .arithmetic .add (.direct 3) (.direct 6) (.direct 7),
   .branch .eq (.indirect 7) (.constant 0) (pc+7),
   .arithmetic .add (.constant 1) (.constant 0) (.indirect 9),
   .arithmetic .add (.direct 3) (.constant 0) (.direct 5),
   .branch .eq (.constant 0) (.constant 0) (pc+11),
   .arithmetic .add (.direct 3) (.direct 8) (.direct 3),
   .arithmetic .add (.direct 9) (.constant 1) (.direct 9),
   .branch .eq (.constant 0) (.constant 0) pc,
   .arithmetic .add (.constant 0) (.constant 0) (.direct 5)]

def pivotSearch : Block := ⟨11, fun pc => (pivotCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

structure Scan (m : Memory) (t stop c w f : ℕ) : Prop where
  row : m 3=(t:ℤ)
  finish : m 4=(stop:ℤ)
  col : m 6=(c:ℤ)
  width : m 8=(w:ℤ)
  flag : m 9=(f:ℤ)

private theorem Scan.keep {m z : Memory} {t stop c w f : ℕ} (h : Scan m t stop c w f)
    (fr : ∀ j, j ≠ 7 → z j=m j) : Scan z t stop c w f :=
  ⟨(fr 3 (by decide)).trans h.row,(fr 4 (by decide)).trans h.finish,(fr 6 (by decide)).trans h.col,
   (fr 8 (by decide)).trans h.width,(fr 9 (by decide)).trans h.flag⟩

private theorem readBitAt {m : Memory} {reg idx : ℕ} {b : Bool}
    (ptr : m reg=(idx:ℤ)) (v : m idx=encodeBit b) : ANTLocal.IntRAM.read m (.indirect reg)=some (encodeBit b) := by
  simp only [ANTLocal.IntRAM.read,ptr,Int.natCast_nonneg,if_true,Int.toNat_natCast,v]

private theorem test (P : Program) (pc B t stop c w f : ℕ) (m : Memory) (marked entry : Bool)
    (loc : Occurs P pc pivotSearch) (safe : StoreBound B m) (h : Scan m t stop c w f)
    (tl : 10 ≤ t) (mv : m f=encodeBit marked) (ev : m (t+c)=encodeBit entry) (cap : t+c ≤ B) :
    ∃ u, BoundedPath P ⟨pc+1,m⟩ ⟨if marked || !entry then pc+7 else pc+4,u⟩ 3 B ∧
      Scan u t stop c w f ∧ ∀ j, j ≠ 7 → u j=m j := by
  have a : P.getD (pc+1) .halt=.branch .ne (.indirect 9) (.constant 0) (pc+7) := loc ⟨1,by decide⟩
  have b : P.getD (pc+2) .halt=.arithmetic .add (.direct 3) (.direct 6) (.direct 7) := loc ⟨2,by decide⟩
  have d : P.getD (pc+3) .halt=.branch .eq (.indirect 7) (.constant 0) (pc+7) := loc ⟨3,by decide⟩
  have mr := readBitAt h.flag mv
  cases marked with
  | true =>
    have st : step P ⟨pc+1,m⟩=some ⟨pc+7,m⟩ := by unfold step;rw [a];simp only [mr,encodeBit];rfl
    exact ⟨m,by simpa using boundedPath_mono (unchangedStep st safe) (show 1 ≤ 3 by decide),h,fun j _ => rfl⟩
  | false =>
    have st : step P ⟨pc+1,m⟩=some ⟨pc+2,m⟩ := by unfold step;rw [a];simp only [mr,encodeBit];rfl
    let u := Function.update m 7 ((t+c:ℕ):ℤ)
    have set : BoundedPath P ⟨pc+2,m⟩ ⟨pc+3,u⟩ 1 B := registerWrite_path b
      (congrArg some h.row) (congrArg some h.col) (by simp [arithmetic]) rfl safe cap
    have fr (j : ℕ) (ne : j ≠ 7) : u j=m j := Function.update_of_ne ne _ _
    have rr := readBitAt (m:=u) (reg:=7) (idx:=t+c) (Function.update_self ..)
        ((fr _ (by omega)).trans ev)
    have st2 : step P ⟨pc+3,u⟩=some ⟨if false || !entry then pc+7 else pc+4,u⟩ := by
      cases entry <;> unfold step <;> rw [d] <;> simp only [rr,encodeBit] <;> rfl
    exact ⟨u,boundedPath_trans (unchangedStep st safe) (boundedPath_trans set (unchangedStep st2 (boundedPath_final set))),h.keep fr,fr⟩

private theorem mark (P : Program) (pc B t stop c w f : ℕ) (m : Memory)
    (loc : Occurs P pc pivotSearch) (safe : StoreBound B m) (h : Scan m t stop c w f) (fl : 10 ≤ f)
    (cap : 1 ≤ B) :
    ∃ z, BoundedPath P ⟨pc+4,m⟩ ⟨pc+11,z⟩ 3 B ∧
      z 5=(t:ℤ) ∧ z f=1 ∧ ∀ j, j ≠ 5 → j ≠ f → z j=m j := by
  have a : P.getD (pc+4) .halt=.arithmetic .add (.constant 1) (.constant 0) (.indirect 9) := loc ⟨4,by decide⟩
  have b : P.getD (pc+5) .halt=.arithmetic .add (.direct 3) (.constant 0) (.direct 5) := loc ⟨5,by decide⟩
  have d : P.getD (pc+6) .halt=.branch .eq (.constant 0) (.constant 0) (pc+11) := loc ⟨6,by decide⟩
  let u:=Function.update m f (1:ℤ)
  let z:=Function.update u 5 (t:ℤ)
  have write : BoundedPath P ⟨pc+4,m⟩ ⟨pc+5,u⟩ 1 B := registerWrite_path a
    (x:=1) (y:=0) rfl rfl rfl (by simp [address,h.flag]) safe cap
  have val : u 3=(t:ℤ) := (Function.update_of_ne (by omega : 3 ≠ f) _ _).trans h.row
  have ptr : BoundedPath P ⟨pc+5,u⟩ ⟨pc+6,z⟩ 1 B := registerWrite_path b
    (congrArg some val) (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final write) (val ▸ (boundedPath_final write) 3)
  have back : step P ⟨pc+6,z⟩=some ⟨pc+11,z⟩ := by unfold step;rw [d];rfl
  exact ⟨z,boundedPath_trans write (boundedPath_trans ptr (unchangedStep back (boundedPath_final ptr))),
    Function.update_self ..,by simp [z,u,Function.update_of_ne (show f ≠ 5 by omega)],fun j h1 h2 =>
      (Function.update_of_ne h1 _ _).trans (Function.update_of_ne h2 _ _)⟩

private theorem advance (P : Program) (pc B t stop c w f : ℕ) (m : Memory)
    (loc : Occurs P pc pivotSearch) (safe : StoreBound B m) (h : Scan m t stop c w f)
    (rc : t+w ≤ B) (fc : f+1 ≤ B) :
    ∃ v, BoundedPath P ⟨pc+7,m⟩ ⟨pc,v⟩ 3 B ∧
      Scan v (t+w) stop c w (f+1) ∧ ∀ j, j ≠ 3 → j ≠ 9 → v j=m j := by
  have a : P.getD (pc+7) .halt=.arithmetic .add (.direct 3) (.direct 8) (.direct 3) := loc ⟨7,by decide⟩
  have b : P.getD (pc+8) .halt=.arithmetic .add (.direct 9) (.constant 1) (.direct 9) := loc ⟨8,by decide⟩
  have d : P.getD (pc+9) .halt=.branch .eq (.constant 0) (.constant 0) pc := loc ⟨9,by decide⟩
  let u:=Function.update m 3 ((t+w:ℕ):ℤ)
  let v:=Function.update u 9 ((f+1:ℕ):ℤ)
  have stepRow : BoundedPath P ⟨pc+7,m⟩ ⟨pc+8,u⟩ 1 B := registerWrite_path a
    (congrArg some h.row) (congrArg some h.width) (by simp [arithmetic]) rfl safe rc
  have uf : u 9=(f:ℤ) := (Function.update_of_ne (by decide : 9 ≠ 3) _ _).trans h.flag
  have stepFlag : BoundedPath P ⟨pc+8,u⟩ ⟨pc+9,v⟩ 1 B := registerWrite_path b
    (congrArg some uf) (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final stepRow) fc
  have back : step P ⟨pc+9,v⟩=some ⟨pc,v⟩ := by unfold step;rw [d];rfl
  have frame (j : ℕ) (ne3 : j ≠ 3) (ne9 : j ≠ 9) : v j=m j :=
    (Function.update_of_ne ne9 _ _).trans (Function.update_of_ne ne3 _ _)
  exact ⟨v,boundedPath_trans stepRow (boundedPath_trans stepFlag (unchangedStep back (boundedPath_final stepFlag))),
    ⟨by simp [v,u],(frame _ (by decide) (by decide)).trans h.finish,
     (frame _ (by decide) (by decide)).trans h.col,(frame _ (by decide) (by decide)).trans h.width,
     Function.update_self ..⟩,frame⟩

/-- Search a whole column, returning either the first unmarked pivot row or
the sentinel zero. The search marks precisely the returned row in memory. -/
theorem pivotSearch_run (P : Program) (pc B t c w f count : ℕ) (m : Memory)
    (loc : Occurs P pc pivotSearch) (safe : StoreBound B m) (h : Scan m t (t+w*count) c w f)
    (tl : 10 ≤ t) (fl : 10 ≤ f) (cw : c<w) (tc : t+w*count ≤ B) (fc : f+count ≤ B)
    (separate : t+w*count ≤ f ∨ f+count ≤ t)
    (marks bits : ℕ → Bool) (mv : ∀ i<count, m (f+i)=encodeBit (marks i))
    (ev : ∀ i<count, m (t+w*i+c)=encodeBit (bits i)) :
    ∃ z r, BoundedPath P ⟨pc,m⟩ ⟨pc+11,z⟩ (7*count+2) B ∧ r ≤ count ∧
      (∀ i<r, marks i=true ∨ bits i=false) ∧
      (r<count → marks r=false ∧ bits r=true) ∧
      z 5=(if r<count then ((t+w*r:ℕ):ℤ) else 0) ∧
      (∀ i<count, z (f+i)=encodeBit (if i=r then true else marks i)) ∧
      ∀ j, j ≠ 3 → j ≠ 5 → j ≠ 7 → j ≠ 9 →
        (j<f ∨ f+count ≤ j) → z j=m j := by
  have start : P.getD pc .halt=.branch .ge (.direct 3) (.direct 4) (pc+10) := loc ⟨0,by decide⟩
  have failure : P.getD (pc+10) .halt=.arithmetic .add (.constant 0) (.constant 0) (.direct 5) := loc ⟨10,by decide⟩
  induction count generalizing t f m marks bits with
  | zero =>
    have st : step P ⟨pc,m⟩=some ⟨pc+10,m⟩ := by
      unfold step;rw [start];simp [ANTLocal.IntRAM.read,comparison,h.row,h.finish]
    let z:=Function.update m 5 (0:ℤ)
    have write : BoundedPath P ⟨pc+10,m⟩ ⟨pc+11,z⟩ 1 B :=
      registerWrite_path failure (x:=0) (y:=0) rfl rfl rfl rfl safe (Nat.zero_le B)
    exact ⟨z,0,by simpa using boundedPath_trans (unchangedStep st safe) write,le_rfl,
      fun _ hi => by omega,fun hi => by omega,by simp [z],fun _ hi => by omega,fun j _ ne _ _ _ =>
        Function.update_of_ne ne _ _⟩
  | succ n ih =>
    let stop:=t+w*(n+1)
    have fin : t+w+w*n=stop := by dsimp [stop];ring
    have rc : t+w ≤ B := by rw [Nat.mul_succ] at tc;omega
    have pos : t<stop := by dsimp [stop];rw [Nat.mul_succ];omega
    have st : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
      unfold step;rw [start];simp [ANTLocal.IntRAM.read,comparison,h.row,h.finish];omega
    obtain ⟨u,tested,ctrl,fr⟩ := test P pc B t stop c w f m (marks 0) (bits 0) loc safe h tl
      (by simpa using mv 0 (by omega)) (by simpa using ev 0 (by omega)) (by omega)
    have begin := boundedPath_trans (unchangedStep st safe) tested
    by_cases take : marks 0=false ∧ bits 0=true
    · rw [take.1,take.2] at begin
      obtain ⟨z,flagged,ptr,yes,frame⟩ := mark P pc B t stop c w f u loc (boundedPath_final begin)
        ctrl fl (by omega)
      refine ⟨z,0,boundedPath_mono (boundedPath_trans begin flagged) (by omega),by omega,
        fun _ hi => by omega,fun _ => take,by simpa using ptr,?_,?_⟩
      · intro i hi
        by_cases iz : i=0
        · simpa [iz,encodeBit] using yes
        · simpa [iz] using (frame (f+i) (by omega) (by omega)).trans ((fr (f+i) (by omega)).trans (mv i hi))
      · intro j _ off5 off7 _ outside
        exact (frame j off5 (by omega)).trans (fr j off7)
    · have retry : (marks 0 || !bits 0)=true := by
        cases a : marks 0 <;> cases b : bits 0 <;> simp [a,b] at take ⊢
      have firstBad : marks 0=true ∨ bits 0=false := by
        cases a : marks 0 <;> cases b : bits 0 <;> simp [a,b] at take ⊢
      rw [retry] at begin
      obtain ⟨v,moved,ctrl',vf⟩ := advance P pc B t stop c w f u loc (boundedPath_final begin)
        ctrl rc (by omega)
      have head := boundedPath_trans begin moved
      have prev (j : ℕ) (o3 : j ≠ 3) (o7 : j ≠ 7) (o9 : j ≠ 9) : v j=m j := (vf _ o3 o9).trans (fr _ o7)
      have ctrl'' : Scan v (t+w) ((t+w)+w*n) c w (f+1) := fin.symm ▸ ctrl'
      have shift (i : ℕ) : t+w+w*i=t+w*(i+1) := by ring
      have vmarks (i : ℕ) (hi : i<n) : v (f+1+i)=encodeBit (marks (i+1)) := by
        rw [prev _ (by omega) (by omega) (by omega),show f+1+i=f+(i+1) by omega]
        exact mv _ (by omega)
      have vbits (i : ℕ) (hi : i<n) : v (t+w+w*i+c)=encodeBit (bits (i+1)) := by
        rw [prev _ (by omega) (by omega) (by omega),shift]
        exact ev _ (by omega)
      obtain ⟨z,r,path,rb,bad,chosen,ptr,flags,keep⟩ := ih (t+w) (f+1) v (boundedPath_final head) ctrl''
        (by omega) (by omega) (fin ▸ tc) (by omega) (by rw [fin]; change t+w*(n+1) ≤ f+1 ∨ _; omega)
        (fun i => marks (i+1)) (fun i => bits (i+1)) vmarks vbits
      refine ⟨z,r+1,boundedPath_mono (boundedPath_trans head path) (by omega),by omega,?_,?_,?_,?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact firstBad
        | succ i => exact bad i (by omega)
      · intro hi
        exact chosen (by omega)
      · simpa [shift, Nat.succ_lt_succ_iff] using ptr
      · intro i hi
        cases i with
        | zero =>
          have initial := (keep f (by omega) (by omega) (by omega) (by omega) (.inl (by omega))).trans
            (prev f (by omega) (by omega) (by omega))
          simpa using initial.trans (by simpa using mv 0 (by omega))
        | succ i => simpa [Nat.add_assoc,Nat.add_comm 1] using flags i (by omega)
      · intro j o3 o5 o7 o9 outside
        exact (keep j o3 o5 o7 o9 (by omega)).trans (prev j o3 o7 o9)

end AntStatements.Ch15.SEFParityRows
