/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_3_1
import Mathlib.Tactic

/-! Binary row addition in the parity relation matrix of Algorithm SEF.
The same loop traverses the augmented witness columns. The entire matrix
occupies cells containing only zero or one. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing

def encodeBit : Bool → ℤ | false => 0 | true => 1

/-- Registers 0 and 1 are the target and pivot cursors respectively;
register 2 holds the address just beyond the target row. -/
def addRowCode (pc : ℕ) : Program :=
  [.branch .ge (.direct 0) (.direct 2) (pc+6),
   .branch .eq (.indirect 1) (.constant 0) (pc+3),
   .arithmetic .sub (.constant 1) (.indirect 0) (.indirect 0),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .branch .eq (.constant 0) (.constant 0) pc]

def addRow : Block := ⟨6, fun pc => (addRowCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

private theorem read_at {m : Memory} {reg ptr : ℕ} (r : m reg=(ptr:ℤ)) :
    ANTLocal.IntRAM.read m (.indirect reg) = some (m ptr) := by
  simp [ANTLocal.IntRAM.read,r]

private theorem address_at {m : Memory} {reg ptr : ℕ} (r : m reg=(ptr:ℤ)) :
    address m (.indirect reg)=some ptr := by simp [address,r]

private theorem column (P : Program) (pc B t p stop : ℕ) (m : Memory)
    (loc : Occurs P pc addRow) (safe : StoreBound B m)
    (tc : m 0=(t:ℤ)) (pr : m 1=(p:ℤ)) (last : m 2=(stop:ℤ))
    (tl : 3 ≤ t) (more : t < stop) (tcost : t+1 ≤ B) (pcost : p+1 ≤ B)
    (a b : Bool) (av : m t=encodeBit a) (bv : m p=encodeBit b) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc,z⟩ 6 B ∧
      z 0=((t+1:ℕ):ℤ) ∧ z 1=((p+1:ℕ):ℤ) ∧ z t=encodeBit (a ^^ b) ∧
      ∀ i, 2 ≤ i → i ≠ t → z i=m i := by
  have i0 : P.getD pc .halt = .branch .ge (.direct 0) (.direct 2) (pc+6) := loc ⟨0,by decide⟩
  have i1 : P.getD (pc+1) .halt = .branch .eq (.indirect 1) (.constant 0) (pc+3) := loc ⟨1,by decide⟩
  have i2 : P.getD (pc+2) .halt = .arithmetic .sub (.constant 1) (.indirect 0) (.indirect 0) := loc ⟨2,by decide⟩
  have i3 : P.getD (pc+3) .halt = .arithmetic .add (.direct 0) (.constant 1) (.direct 0) := loc ⟨3,by decide⟩
  have i4 : P.getD (pc+4) .halt = .arithmetic .add (.direct 1) (.constant 1) (.direct 1) := loc ⟨4,by decide⟩
  have i5 : P.getD (pc+5) .halt = .branch .eq (.constant 0) (.constant 0) pc := loc ⟨5,by decide⟩
  have enter : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
    unfold step
    rw [i0]
    simp [ANTLocal.IntRAM.read,comparison,tc,last,Nat.not_le.mpr more]
  have affected : ∃ u, BoundedPath P ⟨pc+1,m⟩ ⟨pc+3,u⟩ 2 B ∧
      u t=encodeBit (a ^^ b) ∧ ∀ i, i ≠ t → u i=m i := by
    cases b with
    | false =>
      have st : step P ⟨pc+1,m⟩=some ⟨pc+3,m⟩ := by
        unfold step
        rw [i1]
        simp [ANTLocal.IntRAM.read,comparison,pr,bv,encodeBit]
      exact ⟨m,boundedPath_mono (unchangedStep st safe) (by decide),by simpa using av,fun _ _ => rfl⟩
    | true =>
      have st : step P ⟨pc+1,m⟩=some ⟨pc+2,m⟩ := by
        unfold step
        rw [i1]
        simp [ANTLocal.IntRAM.read,comparison,pr,bv,encodeBit]
      have subtract : arithmetic .sub 1 (encodeBit a)=some (encodeBit (a ^^ true)) := by cases a <;> rfl
      have bound : (encodeBit (a ^^ true)).natAbs ≤ B := by cases a <;> simp [encodeBit] <;> omega
      have path := registerWrite_path i2 (x:=1) rfl ((read_at tc).trans (congrArg some av))
        subtract (address_at tc) safe bound
      exact ⟨_,boundedPath_trans (unchangedStep st safe) path,Function.update_self ..,
        fun _ hi => Function.update_of_ne hi _ _⟩
  obtain ⟨u,modPath,updated,frame⟩ := affected
  have ut := (frame 0 (by omega)).trans tc
  have up := (frame 1 (by omega)).trans pr
  let v:= Function.update u 0 ((t+1:ℕ):ℤ)
  let z:= Function.update v 1 ((p+1:ℕ):ℤ)
  have nextT : BoundedPath P ⟨pc+3,u⟩ ⟨pc+4,v⟩ 1 B :=
    registerWrite_path i3 (congrArg some ut) (y:=1) rfl (by simp [arithmetic]) rfl
      (boundedPath_final modPath) (show ((t+1:ℕ):ℤ).natAbs ≤ B from tcost)
  have vp : v 1=(p:ℤ) := by simpa [v] using up
  have nextP : BoundedPath P ⟨pc+4,v⟩ ⟨pc+5,z⟩ 1 B :=
    registerWrite_path i4 (congrArg some vp) (y:=1) rfl (by simp [arithmetic]) rfl
      (boundedPath_final nextT) (show ((p+1:ℕ):ℤ).natAbs ≤ B from pcost)
  have back : step P ⟨pc+5,z⟩=some ⟨pc,z⟩ := by unfold step; rw [i5]; rfl
  refine ⟨z,boundedPath_trans (unchangedStep enter safe) (boundedPath_trans modPath
    (boundedPath_trans nextT (boundedPath_trans nextP (unchangedStep back (boundedPath_final nextP))))),
    by simp [z,v],by simp [z],?_,?_⟩
  · simpa [z,v,Function.update_of_ne (show t ≠ 1 by omega),Function.update_of_ne (show t ≠ 0 by omega)]
      using updated
  · intro i hi ne
    simpa [z,v,Function.update_of_ne (show i ≠ 1 by omega),Function.update_of_ne (show i ≠ 0 by omega)]
      using frame i ne

/-- Execute the complete row, including any augmented certificate bits in
the supplied width. Only the target row and two cursors can change. -/
theorem addRow_run (P : Program) (pc B t p width : ℕ) (m : Memory)
    (loc : Occurs P pc addRow) (safe : StoreBound B m)
    (tc : m 0=(t:ℤ)) (pr : m 1=(p:ℤ)) (last : m 2=((t+width:ℕ):ℤ))
    (tl : 3 ≤ t) (pl : 3 ≤ p) (tcost : t+width ≤ B) (pcost : p+width ≤ B)
    (disjoint : t+width ≤ p ∨ p+width ≤ t)
    (a b : ℕ → Bool) (av : ∀ i<width, m (t+i)=encodeBit (a i))
    (bv : ∀ i<width, m (p+i)=encodeBit (b i)) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+6,z⟩ (6*width+1) B ∧
      z 0=((t+width:ℕ):ℤ) ∧ z 1=((p+width:ℕ):ℤ) ∧
      (∀ i<width, z (t+i)=encodeBit (a i ^^ b i)) ∧
      ∀ i, 2 ≤ i → (i<t ∨ t+width ≤ i) → z i=m i := by
  induction width generalizing t p m a b with
  | zero =>
    have i0 : P.getD pc .halt = .branch .ge (.direct 0) (.direct 2) (pc+6) := loc ⟨0,by decide⟩
    have h : step P ⟨pc,m⟩=some ⟨pc+6,m⟩ := by
      unfold step
      rw [i0]
      simp [ANTLocal.IntRAM.read,comparison,tc,last]
    exact ⟨m,unchangedStep h safe,tc,pr,fun i hi => by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,single,ut,up,ub,uf⟩ := column P pc B t p (t+(n+1)) m loc safe tc pr last
      tl (by omega) (by omega) (by omega) (a 0) (b 0) (av 0 (by omega)) (bv 0 (by omega))
    have endEq : t+1+n=t+(n+1) := by omega
    have pEq : p+1+n=p+(n+1) := by omega
    have ue : u 2=((t+1+n:ℕ):ℤ) := by rw [uf 2 (by decide) (by omega),last,endEq]
    have ar (i : ℕ) (hi : i<n) : u (t+1+i)=encodeBit (a (i+1)) := by
      rw [uf _ (by omega) (by omega),show t+1+i=t+(i+1) by omega]
      exact av _ (by omega)
    have br (i : ℕ) (hi : i<n) : u (p+1+i)=encodeBit (b (i+1)) := by
      rw [uf _ (by omega) (by omega),show p+1+i=p+(i+1) by omega]
      exact bv _ (by omega)
    obtain ⟨z,tail,zt,zp,rows,fr⟩ := ih (t+1) (p+1) u (boundedPath_final single) ut up ue
      (by omega) (by omega) (by omega) (by omega) (by omega) _ _ ar br
    refine ⟨z,boundedPath_mono (boundedPath_trans single tail) (by omega),by simpa only [endEq] using zt,
      by simpa only [pEq] using zp,?_,?_⟩
    · intro i hi
      cases i with
      | zero => simpa using (fr t (by omega) (.inl (by omega))).trans ub
      | succ i =>
        simpa [Nat.add_assoc,Nat.add_comm 1] using rows i (by omega)
    · intro i hi outside
      exact (fr i hi (by omega)).trans (uf i hi (by omega))

end AntStatements.Ch15.SEFParityRows
