/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParityRows
import Mathlib.Tactic

/-! A full pivot-row sweep on the SEF augmented relation matrix. The
pivot row is kept in place and its witness columns undergo the same row
operations as the parity columns. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing


/-- Registers 3–8 are the current row pointer, matrix end, pivot row,
pivot column, temporary cell pointer and augmented width. -/
def sweepCode (pc : ℕ) : Program :=
  [.branch .ge (Operand.direct 3) (Operand.direct 4) (pc+15),
   .branch .eq (Operand.direct 3) (Operand.direct 5) (pc+13),
   .arithmetic .add (Operand.direct 3) (Operand.direct 6) (.direct 7),
   .branch .eq (Operand.indirect 7) (Operand.constant 0) (pc+13),
   .arithmetic .add (Operand.direct 3) (Operand.constant 0) (.direct 0),
   .arithmetic .add (Operand.direct 5) (Operand.constant 0) (.direct 1),
   .arithmetic .add (Operand.direct 3) (Operand.direct 8) (.direct 2)] ++
    addRowCode (pc+7) ++
    [.arithmetic .add (Operand.direct 3) (Operand.direct 8) (.direct 3),
     .branch .eq (Operand.constant 0) (Operand.constant 0) pc]

def sweep : Block := ⟨15, fun pc => (sweepCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

private theorem inner {P : Program} {pc : ℕ} (loc : Occurs P pc sweep) : Occurs P (pc+7) addRow := by
  intro i
  have len : i.val < 6 := i.isLt
  have h := loc (⟨7+i.val,by change 7+i.val<15; omega⟩ : Fin sweep.length)
  rw [show pc+7+i.val=pc+(7+i.val) by omega]
  convert h using 1
  fin_cases i <;> rfl

structure Controls (m : Memory) (t stop p c w : ℕ) : Prop where
  target : m 3=(t:ℤ)
  finish : m 4=(stop:ℤ)
  pivot : m 5=(p:ℤ)
  col : m 6=(c:ℤ)
  width : m 8=(w:ℤ)

private theorem Controls.frame {m z : Memory} {t stop p c w : ℕ} (h : Controls m t stop p c w)
    (fr : ∀ i, 3 ≤ i → i ≠ 7 → z i=m i) : Controls z t stop p c w :=
  ⟨(fr _ (by decide) (by decide)).trans h.target,(fr _ (by decide) (by decide)).trans h.finish,
    (fr _ (by decide) (by decide)).trans h.pivot,(fr _ (by decide) (by decide)).trans h.col,
    (fr _ (by decide) (by decide)).trans h.width⟩

def eliminated (t p c : ℕ) (a b : ℕ → Bool) (j : ℕ) : Bool :=
  if t=p ∨ a c=false then a j else a j ^^ b j

private theorem active (P : Program) (pc B t stop p c w : ℕ) (m : Memory) (a b : ℕ → Bool)
    (loc : Occurs P pc sweep) (safe : StoreBound B m) (h : Controls m t stop p c w)
    (tl : 9 ≤ t) (pl : 9 ≤ p) (tcost : t+w ≤ B) (pcost : p+w ≤ B)
    (disjoint : t+w ≤ p ∨ p+w ≤ t)
    (av : ∀ j<w, m (t+j)=encodeBit (a j)) (bv : ∀ j<w, m (p+j)=encodeBit (b j)) :
    ∃ z, BoundedPath P ⟨pc+4,m⟩ ⟨pc+13,z⟩ (4+6*w) B ∧
      Controls z t stop p c w ∧ (∀ j<w, z (t+j)=encodeBit (a j ^^ b j)) ∧
      ∀ i, 3 ≤ i → (i<t ∨ t+w ≤ i) → z i=m i := by
  have i4 : P.getD (pc+4) .halt=.arithmetic .add (Operand.direct 3) (Operand.constant 0) (.direct 0) := loc ⟨4,by decide⟩
  have i5 : P.getD (pc+5) .halt=.arithmetic .add (Operand.direct 5) (Operand.constant 0) (.direct 1) := loc ⟨5,by decide⟩
  have i6 : P.getD (pc+6) .halt=.arithmetic .add (Operand.direct 3) (Operand.direct 8) (.direct 2) := loc ⟨6,by decide⟩
  let m1 := Function.update m 0 (t:ℤ)
  let m2 := Function.update m1 1 (p:ℤ)
  let m3 := Function.update m2 2 ((t+w:ℕ):ℤ)
  have p1 : BoundedPath P ⟨pc+4,m⟩ ⟨pc+5,m1⟩ 1 B := registerWrite_path i4
    (congrArg some h.target) (y:=0) rfl (by simp [arithmetic]) rfl safe (by change t ≤ B;omega)
  have pp : m1 5=(p:ℤ) := by simpa [m1] using h.pivot
  have p2 : BoundedPath P ⟨pc+5,m1⟩ ⟨pc+6,m2⟩ 1 B := registerWrite_path i5
    (congrArg some pp) (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final p1) (by change p ≤ B;omega)
  have tt : m2 3=(t:ℤ) := by simpa [m2,m1] using h.target
  have ww : m2 8=(w:ℤ) := by simpa [m2,m1] using h.width
  have p3 : BoundedPath P ⟨pc+6,m2⟩ ⟨pc+7,m3⟩ 1 B := registerWrite_path i6
    (congrArg some tt) (congrArg some ww) (by simp [arithmetic]) rfl (boundedPath_final p2) tcost
  have keep (i : ℕ) (hi : 3 ≤ i) : m3 i=m i := by
    simp [m3,m2,m1,Function.update_of_ne (show i ≠ 2 by omega),Function.update_of_ne (show i ≠ 1 by omega),
      Function.update_of_ne (show i ≠ 0 by omega)]
  obtain ⟨z,run,_,_,data,frame⟩ := addRow_run P (pc+7) B t p w m3 (inner loc) (boundedPath_final p3)
    (by simp [m3,m2,m1]) (by simp [m3,m2]) (by simp [m3]) (by omega) (by omega) tcost pcost disjoint
    a b (fun j hj => (keep _ (by omega)).trans (av j hj)) (fun j hj => (keep _ (by omega)).trans (bv j hj))
  have fr (i : ℕ) (hi : 3 ≤ i) (off : i<t ∨ t+w ≤ i) : z i=m i :=
    (frame i (by omega) off).trans (keep i hi)
  exact ⟨z,boundedPath_mono (boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans p3 run)))
      (by omega),
    ⟨(fr 3 (by decide) (.inl (by omega))).trans h.target,(fr 4 (by decide) (.inl (by omega))).trans h.finish,
     (fr 5 (by decide) (.inl (by omega))).trans h.pivot,(fr 6 (by decide) (.inl (by omega))).trans h.col,
     (fr 8 (by decide) (.inl (by omega))).trans h.width⟩,data,fr⟩

private theorem testRow (P : Program) (pc B t stop p c w : ℕ) (m : Memory) (a b : ℕ → Bool)
    (loc : Occurs P pc sweep) (safe : StoreBound B m) (h : Controls m t stop p c w)
    (tl : 9 ≤ t) (pl : 9 ≤ p) (cw : c<w) (tcost : t+w ≤ B) (pcost : p+w ≤ B)
    (disjoint : t=p ∨ t+w ≤ p ∨ p+w ≤ t)
    (av : ∀ j<w, m (t+j)=encodeBit (a j)) (bv : ∀ j<w, m (p+j)=encodeBit (b j)) :
    ∃ z, BoundedPath P ⟨pc+1,m⟩ ⟨pc+13,z⟩ (7+6*w) B ∧
      Controls z t stop p c w ∧ (∀ j<w, z (t+j)=encodeBit (eliminated t p c a b j)) ∧
      ∀ i, 3 ≤ i → i ≠ 7 → (i<t ∨ t+w ≤ i) → z i=m i := by
  have i1 : P.getD (pc+1) .halt=.branch .eq (Operand.direct 3) (Operand.direct 5) (pc+13) := loc ⟨1,by decide⟩
  have i2 : P.getD (pc+2) .halt=.arithmetic .add (Operand.direct 3) (Operand.direct 6) (.direct 7) := loc ⟨2,by decide⟩
  have i3 : P.getD (pc+3) .halt=.branch .eq (Operand.indirect 7) (Operand.constant 0) (pc+13) := loc ⟨3,by decide⟩
  by_cases eq : t=p
  · have skip : step P ⟨pc+1,m⟩=some ⟨pc+13,m⟩ := by
      unfold step;rw [i1];simp [ANTLocal.IntRAM.read,comparison,h.target,h.pivot,eq]
    exact ⟨m,boundedPath_mono (unchangedStep skip safe) (by omega),h,by simpa [eliminated,eq] using av,
      fun _ _ _ _ => rfl⟩
  have enter : step P ⟨pc+1,m⟩=some ⟨pc+2,m⟩ := by
    unfold step;rw [i1];simp [ANTLocal.IntRAM.read,comparison,h.target,h.pivot,eq]
  let u:=Function.update m 7 ((t+c:ℕ):ℤ)
  have set : BoundedPath P ⟨pc+2,m⟩ ⟨pc+3,u⟩ 1 B := registerWrite_path i2
    (congrArg some h.target) (congrArg some h.col) (by simp [arithmetic]) rfl safe (by change t+c ≤ B;omega)
  have fr (i : ℕ) (off : i ≠ 7) : u i=m i := Function.update_of_ne off _ _
  have readPtr : u 7=((t+c:ℕ):ℤ) := Function.update_self ..
  have readBit : u (t+c)=encodeBit (a c) := (fr _ (by omega)).trans (av c cw)
  have indexed : ANTLocal.IntRAM.read u (.indirect 7)=some (encodeBit (a c)) := by
    simp only [ANTLocal.IntRAM.read,readPtr,Int.natCast_nonneg,if_true,Int.toNat_natCast,readBit]
  have ctrl := h.frame fun i _ off => fr i off
  have pre := boundedPath_trans (unchangedStep enter safe) set
  cases bval : a c with
  | false =>
    have skip : step P ⟨pc+3,u⟩=some ⟨pc+13,u⟩ := by
      unfold step;rw [i3];simp only [indexed,bval,encodeBit];rfl
    refine ⟨u,boundedPath_mono (boundedPath_trans pre (unchangedStep skip (boundedPath_final set))) (by omega),
      ctrl,?_,fun i _ off _ => fr i off⟩
    intro j hj
    simpa [eliminated,bval] using (fr _ (by omega : t+j ≠ 7)).trans (av j hj)
  | true =>
    have choose : step P ⟨pc+3,u⟩=some ⟨pc+4,u⟩ := by
      unfold step;rw [i3];simp only [indexed,bval,encodeBit];rfl
    obtain ⟨z,path,control,bits,frame⟩ := active P pc B t stop p c w u a b loc (boundedPath_final set) ctrl
      tl pl tcost pcost (disjoint.resolve_left eq) (fun j hj => (fr _ (by omega)).trans (av j hj))
      (fun j hj => (fr _ (by omega)).trans (bv j hj))
    exact ⟨z,boundedPath_mono (boundedPath_trans pre (boundedPath_trans (unchangedStep choose (boundedPath_final set)) path)) (by omega),
      control,by simpa [eliminated,eq,bval] using bits,fun i hi off ho => (frame _ hi ho).trans (fr _ off)⟩

/-- One Gaussian elimination sweep across any number of rows, including
a pivot inside the scanned matrix. Each augmented row takes at most
10+6w instructions. Storage is checked after every instruction. -/
theorem sweep_run (P : Program) (pc B t p c w count : ℕ) (m : Memory)
    (loc : Occurs P pc sweep) (safe : StoreBound B m) (h : Controls m t (t+w*count) p c w)
    (tl : 9 ≤ t) (pl : 9 ≤ p) (cw : c<w) (tcost : t+w*count ≤ B) (pcost : p+w ≤ B)
    (disjoint : ∀ i<count, t+w*i=p ∨ t+w*i+w ≤ p ∨ p+w ≤ t+w*i)
    (a : ℕ → ℕ → Bool) (b : ℕ → Bool)
    (av : ∀ i<count, ∀ j<w, m (t+w*i+j)=encodeBit (a i j))
    (bv : ∀ j<w, m (p+j)=encodeBit (b j)) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+15,z⟩ ((10+6*w)*count+1) B ∧
      Controls z (t+w*count) (t+w*count) p c w ∧
      (∀ i<count, ∀ j<w, z (t+w*i+j)=encodeBit (eliminated (t+w*i) p c (a i) b j)) ∧
      ∀ i, 9 ≤ i → (i<t ∨ t+w*count ≤ i) → z i=m i := by
  have first : P.getD pc .halt = .branch .ge (.direct 3) (.direct 4) (pc+15) := loc ⟨0,by decide⟩
  have tailAdd : P.getD (pc+13) .halt = .arithmetic .add (.direct 3) (.direct 8) (.direct 3) := loc ⟨13,by decide⟩
  have tailBack : P.getD (pc+14) .halt = .branch .eq (.constant 0) (.constant 0) pc := loc ⟨14,by decide⟩
  induction count generalizing t a m with
  | zero =>
    have st : step P ⟨pc,m⟩=some ⟨pc+15,m⟩ := by
      unfold step;rw [first];simp [ANTLocal.IntRAM.read,comparison,h.target,h.finish]
    exact ⟨m,by simpa using unchangedStep st safe,by simpa using h,fun _ hi => by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    let stop := t+w*(n+1)
    have fin : t+w+w*n=stop := by dsimp [stop];ring
    have inside : t<stop := by dsimp [stop];rw [Nat.mul_succ];omega
    have nextCost : t+w ≤ B := by rw [Nat.mul_succ] at tcost;omega
    have live : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
      have cmp : ¬ (t+w*(n+1):ℕ) ≤ t := Nat.not_le.mpr inside
      unfold step;rw [first];simp [ANTLocal.IntRAM.read,h.target,h.finish,comparison,cmp]
      omega
    obtain ⟨u,path,hctrl,ubits,uf⟩ := testRow P pc B t stop p c w m (a 0) b loc safe h
      tl pl cw nextCost pcost (by simpa using disjoint 0 (by omega)) (by simpa using av 0 (by omega)) bv
    let v := Function.update u 3 ((t+w:ℕ):ℤ)
    have advance : BoundedPath P ⟨pc+13,u⟩ ⟨pc+14,v⟩ 1 B := registerWrite_path tailAdd
      (congrArg some hctrl.target) (congrArg some hctrl.width) (by simp [arithmetic]) rfl
      (boundedPath_final path) nextCost
    have rewind : step P ⟨pc+14,v⟩=some ⟨pc,v⟩ := by unfold step;rw [tailBack];rfl
    have head := boundedPath_trans (unchangedStep live safe) (boundedPath_trans path
      (boundedPath_trans advance (unchangedStep rewind (boundedPath_final advance))))
    have keep (i : ℕ) (hi : 9 ≤ i) (off : i<t ∨ t+w ≤ i) : v i=m i :=
      (Function.update_of_ne (by omega : i ≠ 3) _ _).trans (uf i (by omega) (by omega) off)
    have data (j : ℕ) (hj : j<w) : v (t+j)=encodeBit (eliminated t p c (a 0) b j) :=
      (Function.update_of_ne (by omega : t+j ≠ 3) _ _).trans (ubits j hj)
    have hnext : Controls v (t+w) (t+w+w*n) p c w := by
      rw [fin]
      exact ⟨Function.update_self ..,by simpa [v] using hctrl.finish,by simpa [v] using hctrl.pivot,
        by simpa [v] using hctrl.col,by simpa [v] using hctrl.width⟩
    have shift (i : ℕ) : t+w+w*i=t+w*(i+1) := by ring
    have preservePivot (j : ℕ) (hj : j<w) : v (p+j)=encodeBit (b j) := by
      have dj := disjoint 0 (by omega)
      simp only [Nat.mul_zero,Nat.add_zero] at dj
      rcases dj with same|left|right
      · subst p
        calc
          _ = _ := data j hj
          _ = encodeBit (a 0 j) := by simp [eliminated]
          _ = _ := (by simpa using av 0 (by omega) j hj : m (t+j)=encodeBit (a 0 j)).symm.trans (bv j hj)
      · exact (keep _ (by omega) (.inr (by omega))).trans (bv j hj)
      · exact (keep _ (by omega) (.inl (by omega))).trans (bv j hj)
    have remain (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<w) :
        v (t+w+w*i+j)=encodeBit (a (i+1) j) :=
      (keep _ (by omega) (.inr (by omega))).trans (by rw [shift];exact av _ (by omega) _ hj)
    obtain ⟨z,pathRest,exit,bits,frame⟩ := ih (t+w) v (boundedPath_final head) hnext
      (by omega) (fin ▸ tcost) (fun i hi => by rw [shift];exact disjoint _ (by omega))
      (fun i => a (i+1)) remain preservePivot
    refine ⟨z,boundedPath_mono (boundedPath_trans head pathRest) (by rw [Nat.mul_succ];omega),
      by simpa only [fin] using exit,?_,?_⟩
    · intro i hi j hj
      cases i with
      | zero =>
        simpa using (frame (t+j) (by omega) (.inl (by omega))).trans (data j hj)
      | succ i =>
        simpa only [shift i] using bits i (by omega) j hj
    · intro i hi off
      change i<t ∨ stop ≤ i at off
      exact (frame i hi (by omega)).trans (keep i hi (by omega))

/-- A pivot equal to one clears its column in every distinct row. -/
theorem eliminated_pivot (t p c : ℕ) (a b : ℕ → Bool) (different : t ≠ p) (pivot : b c=true) :
    eliminated t p c a b c=false := by
  cases bit : a c <;> simp [eliminated,different,bit,pivot]

end AntStatements.Ch15.SEFParityRows
