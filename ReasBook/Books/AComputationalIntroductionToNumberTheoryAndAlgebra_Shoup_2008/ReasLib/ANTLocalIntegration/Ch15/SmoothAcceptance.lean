/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothFactorBaseCorrectness
import Mathlib.Tactic

/-! Determine actual trial acceptance by reading the live cofactor word
after all primes have been stripped. A canonical one is the only
accepted cofactor; high zero padding is allowed. -/
@[expose] public section
namespace ANTLocal.Ch15.SmoothTrialDivision
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord bit)

def unitCode (pc : ℕ) : Program :=
  [.arithmetic .add (.direct 6) (.constant 0) (.direct 0),
   .arithmetic .add (.direct 6) (.direct 8) (.direct 1),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 4),
   .branch .ge (.direct 0) (.direct 1) (pc+10),
   .branch .ne (.indirect 0) (.constant 1) (pc+10),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .branch .ge (.direct 0) (.direct 1) (pc+9),
   .branch .ne (.indirect 0) (.constant 0) (pc+10),
   .branch .eq (.constant 0) (.constant 0) (pc+5),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 4)]

def testUnit : Block := ⟨10,fun pc => (unitCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

private theorem readCell {m : Memory} {reg ptr : ℕ} (h : m reg=(ptr:ℤ)) :
    ANTLocal.IntRAM.read m (.indirect reg)=some (m ptr) := by simp [ANTLocal.IntRAM.read,h]

private theorem tail (P : Program) (pc B t k : ℕ) (m : Memory) (loc : Occurs P pc testUnit)
    (safe : StoreBound B m) (start : m 0=(t:ℤ)) (stop : m 1=((t+k:ℕ):ℤ)) (failed : m 4=0)
    (low : 6 ≤ t) (cap : t+k ≤ B) :
    ∃ z, BoundedPath P ⟨pc+6,m⟩ ⟨pc+10,z⟩ (4*k+2) B ∧
      z 4=(if ∀ i<k, m (t+i)=0 then 1 else 0) ∧
      ∀ j, j ≠ 0 → j ≠ 4 → z j=m j := by
  classical
  have a5 : P.getD (pc+5) .halt=.arithmetic .add (.direct 0) (.constant 1) (.direct 0) := loc ⟨5,by decide⟩
  have a6 : P.getD (pc+6) .halt=.branch .ge (.direct 0) (.direct 1) (pc+9) := loc ⟨6,by decide⟩
  have a7 : P.getD (pc+7) .halt=.branch .ne (.indirect 0) (.constant 0) (pc+10) := loc ⟨7,by decide⟩
  have a8 : P.getD (pc+8) .halt=.branch .eq (.constant 0) (.constant 0) (pc+5) := loc ⟨8,by decide⟩
  have a9 : P.getD (pc+9) .halt=.arithmetic .add (.constant 1) (.constant 0) (.direct 4) := loc ⟨9,by decide⟩
  induction k generalizing t m with
  | zero =>
    have done : step P ⟨pc+6,m⟩=some ⟨pc+9,m⟩ := by unfold step;rw [a6];simp [ANTLocal.IntRAM.read,comparison,start,stop]
    let z:=Function.update m 4 (1:ℤ)
    have set : BoundedPath P ⟨pc+9,m⟩ ⟨pc+10,z⟩ 1 B := registerWrite_path a9 (x:=1) (y:=0) rfl rfl rfl rfl
      safe (by change 1 ≤ B; omega)
    exact ⟨z,by simpa using boundedPath_trans (unchangedStep done safe) set,by simp [z],fun _ _ off => Function.update_of_ne off _ _⟩
  | succ k ih =>
    have check : step P ⟨pc+6,m⟩=some ⟨pc+7,m⟩ := by unfold step;rw [a6];simp [ANTLocal.IntRAM.read,comparison,start,stop]
    have read := readCell start
    by_cases h : m t=0
    · have go : step P ⟨pc+7,m⟩=some ⟨pc+8,m⟩ := by unfold step;rw [a7];simp only [read,h];rfl
      have next : step P ⟨pc+8,m⟩=some ⟨pc+5,m⟩ := by unfold step;rw [a8];rfl
      let u:=Function.update m 0 ((t+1:ℕ):ℤ)
      have inc : BoundedPath P ⟨pc+5,m⟩ ⟨pc+6,u⟩ 1 B := registerWrite_path a5 (congrArg some start)
        (y:=1) rfl (by simp [arithmetic]) rfl safe (by change t+1 ≤ B;omega)
      have fr (j : ℕ) (off : j ≠ 0) : u j=m j := Function.update_of_ne off _ _
      have pre := boundedPath_trans (unchangedStep check safe) (boundedPath_trans (unchangedStep go safe)
        (boundedPath_trans (unchangedStep next safe) inc))
      obtain ⟨z,path,data,frame⟩ := ih (t+1) u (boundedPath_final pre) (Function.update_self ..)
        (by rw [fr 1 (by decide),stop];push_cast;ring) ((fr 4 (by decide)).trans failed) (by omega) (by omega)
      have eq : (∀ j<k, u (t+1+j)=0) ↔ ∀ j<k+1, m (t+j)=0 := by
        constructor
        · intro z j hj
          cases j with
          | zero => simpa using h
          | succ j =>
            have v := z j (by omega)
            rw [fr _ (by omega),show t+1+j=t+(j+1) by omega] at v
            exact v
        · intro z j hj
          rw [fr _ (by omega),show t+1+j=t+(j+1) by omega]
          exact z _ (by omega)
      exact ⟨z,boundedPath_mono (boundedPath_trans pre path) (by omega),by simpa only [eq] using data,
          fun j o0 o4 => (frame j o0 o4).trans (fr j o0)⟩
    · have bad : step P ⟨pc+7,m⟩=some ⟨pc+10,m⟩ := by
        unfold step;rw [a7];simp only [read];simp [ANTLocal.IntRAM.read,comparison,h]
      have outside : ¬ ∀ j<k+1, m (t+j)=0 := fun all => h (by simpa using all 0 (by omega))
      exact ⟨m,boundedPath_mono (boundedPath_trans (unchangedStep check safe) (unchangedStep bad safe)) (by omega),
        by simpa only [if_neg outside] using failed,fun _ _ _ => rfl⟩

private theorem single (m : Memory) (t w a : ℕ) (word : NaturalWord m t w a) (width : 0<w) :
    (m t=1 ∧ ∀ i, 0 < i → i<w → m (t+i)=0) ↔ a=1 := by
  have eb (i : ℕ) (hi : 0 < i) : bit 1 i=0 := by
    have fit : 1 < 2^i := Nat.one_lt_pow (by omega : i ≠ 0) (by decide)
    simp [bit,Nat.div_eq_of_lt fit]
  constructor
  · rintro ⟨one,rest⟩
    have isOne : NaturalWord m t w 1 := by
      refine ⟨Nat.one_lt_pow (by omega : w ≠ 0) (by decide),?_⟩
      intro i hi
      cases i with
      | zero => simpa [bit] using one
      | succ i => rw [rest _ (by omega) hi,eb _ (by omega)]
    exact_mod_cast word.value.symm.trans isOne.value
  · rintro rfl
    exact ⟨by simpa [bit] using word.digits 0 width,fun i lo hi => (word.digits i hi).trans (eb i lo)⟩

theorem testUnit_run (P : Program) (pc B t w a : ℕ) (m : Memory) (loc : Occurs P pc testUnit)
    (safe : StoreBound B m) (ptr : m 6=(t:ℤ)) (wid : m 8=(w:ℤ)) (low : 6 ≤ t) (cap : t+w ≤ B)
    (width : 0<w) (word : NaturalWord m t w a) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+10,z⟩ (4*w+4) B ∧ z 4=(if a=1 then 1 else 0) ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → z j=m j := by
  classical
  have a0 : P.getD pc .halt=.arithmetic .add (.direct 6) (.constant 0) (.direct 0) := loc ⟨0,by decide⟩
  have a1 : P.getD (pc+1) .halt=.arithmetic .add (.direct 6) (.direct 8) (.direct 1) := loc ⟨1,by decide⟩
  have a2 : P.getD (pc+2) .halt=.arithmetic .add (.constant 0) (.constant 0) (.direct 4) := loc ⟨2,by decide⟩
  have a3 : P.getD (pc+3) .halt=.branch .ge (.direct 0) (.direct 1) (pc+10) := loc ⟨3,by decide⟩
  have a4 : P.getD (pc+4) .halt=.branch .ne (.indirect 0) (.constant 1) (pc+10) := loc ⟨4,by decide⟩
  have a5 : P.getD (pc+5) .halt=.arithmetic .add (.direct 0) (.constant 1) (.direct 0) := loc ⟨5,by decide⟩
  let u:=Function.update m 0 (t:ℤ)
  let v:=Function.update u 1 ((t+w:ℕ):ℤ)
  let b:=Function.update v 4 (0:ℤ)
  have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B := registerWrite_path a0 (congrArg some ptr)
    (y:=0) rfl (by simp [arithmetic]) rfl safe (by change t ≤ B;omega)
  have up : u 6=(t:ℤ) := by simpa [u] using ptr
  have uw : u 8=(w:ℤ) := by simpa [u] using wid
  have endPtr : BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,v⟩ 1 B := registerWrite_path a1 (congrArg some up)
    (congrArg some uw) (by simp [arithmetic]) rfl (boundedPath_final first) cap
  have reset : BoundedPath P ⟨pc+2,v⟩ ⟨pc+3,b⟩ 1 B := registerWrite_path a2 (x:=0) (y:=0) rfl rfl rfl rfl
    (boundedPath_final endPtr) (Nat.zero_le _)
  have start : b 0=(t:ℤ) := by simp [b,v,u]
  have stop : b 1=((t+w:ℕ):ℤ) := by simp [b,v]
  have step3 : step P ⟨pc+3,b⟩=some ⟨pc+4,b⟩ := by
    unfold step;rw [a3];simp [ANTLocal.IntRAM.read,comparison,start,stop];omega
  have pre := boundedPath_trans first (boundedPath_trans endPtr (boundedPath_trans reset (unchangedStep step3 (boundedPath_final reset))))
  have fr (j : ℕ) (o0 : j ≠ 0) (o1 : j ≠ 1) (o4 : j ≠ 4) : b j=m j := by
    simp [b,v,u,Function.update_of_ne o0,Function.update_of_ne o1,Function.update_of_ne o4]
  have same : b t=m t := fr t (by omega) (by omega) (by omega)
  have rd := readCell start
  by_cases one : m t=1
  · have enter : step P ⟨pc+4,b⟩=some ⟨pc+5,b⟩ := by unfold step;rw [a4];simp only [rd,same,one];rfl
    let q := Function.update b 0 ((t+1:ℕ):ℤ)
    have inc : BoundedPath P ⟨pc+5,b⟩ ⟨pc+6,q⟩ 1 B := registerWrite_path a5 (congrArg some start)
      (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final pre) (by change t+1 ≤ B;omega)
    have qfr (j : ℕ) (o0 : j ≠ 0) : q j=b j := Function.update_of_ne o0 _ _
    obtain ⟨z,path,data,keep⟩ := tail P pc B (t+1) (w-1) q loc (boundedPath_final inc) (Function.update_self ..)
      (by rw [qfr _ (by decide),stop,show t+1+(w-1)=t+w by omega]) (by rw [qfr _ (by decide)];rfl)
      (by omega) (by omega)
    have eq : (∀ i<w-1, q (t+1+i)=0) ↔ a=1 := by
      rw [← single m t w a word width]
      constructor
      · intro h
        refine ⟨one,fun i hi hw => ?_⟩
        have v := h (i-1) (by omega)
        rw [show t+1+(i-1)=t+i by omega,qfr _ (by omega),fr _ (by omega) (by omega) (by omega)] at v
        exact v
      · rintro ⟨_,h⟩ i hi
        rw [qfr _ (by omega),fr _ (by omega) (by omega) (by omega),show t+1+i=t+(i+1) by omega]
        exact h _ (by omega) (by omega)
    exact ⟨z,boundedPath_mono (boundedPath_trans pre (boundedPath_trans (unchangedStep enter (boundedPath_final pre))
      (boundedPath_trans inc path))) (by omega),by simpa only [eq] using data,fun j o0 o1 o4 =>
      (keep j o0 o4).trans ((qfr j o0).trans (fr j o0 o1 o4))⟩
  · have exit : step P ⟨pc+4,b⟩=some ⟨pc+10,b⟩ := by
      unfold step;rw [a4];simp only [rd,same];simp [ANTLocal.IntRAM.read,comparison,one]
    have bad : a ≠ 1 := fun h => one ((single m t w a word width).mpr h).1
    exact ⟨b,boundedPath_mono (boundedPath_trans pre (unchangedStep exit (boundedPath_final pre))) (by omega),
      by simp [b,bad],fr⟩

end ANTLocal.Ch15.SmoothTrialDivision
