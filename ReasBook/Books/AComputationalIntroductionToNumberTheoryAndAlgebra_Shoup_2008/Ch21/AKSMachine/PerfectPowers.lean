/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
import Mathlib.Tactic

/-!
# AKS step 1 on the binary integer RAM

The candidate root, its temporary power, and all other large numbers are
stored in binary word banks. A bounded exponent scan greedily tests the
bits of the candidate roots and leaves the input archive available to the
subsequent order scan.
-/

@[expose] public section

namespace AKS.PowerRAM

/-- Search one power between the bit-prefix `a` and the next prefix boundary.
The midpoint tests exactly the next possible bit of the root. -/
def searchRoot (n k : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (a ^ k = n)
  | j+1, a =>
    let b := a + 2 ^ j
    if b ^ k = n then true
    else if n < b ^ k then searchRoot n k j a
    else searchRoot n k j b

theorem searchRoot_iff {n k j a : ℕ} (hk : 0 < k) :
    searchRoot n k j a = true ↔ ∃ z, a ≤ z ∧ z < a + 2 ^ j ∧ z ^ k = n := by
  induction j generalizing a with
  | zero =>
    simp only [searchRoot, decide_eq_true_eq, pow_zero]
    constructor
    · intro h
      exact ⟨a, le_rfl, by omega, h⟩
    · rintro ⟨z, h0, h1, h2⟩
      obtain rfl : z = a := by omega
      exact h2
  | succ j ih =>
    let b := a + 2 ^ j
    have hwidth : a + 2 ^ (j+1) = b + 2 ^ j := by rw [pow_succ]; simp [b]; omega
    have hpos : 0 < 2 ^ j := pow_pos (by decide) _
    simp only [searchRoot]
    change (if b ^ k = n then true else if n < b ^ k then searchRoot n k j a
      else searchRoot n k j b) = true ↔ _
    rw [hwidth]
    by_cases eqn : b ^ k = n
    · rw [if_pos eqn]
      exact ⟨fun _ => ⟨b, by dsimp [b]; omega, by omega, eqn⟩, fun _ => rfl⟩
    · rw [if_neg eqn]
      by_cases gt : n < b ^ k
      · rw [if_pos gt, ih]
        dsimp [b]
        constructor
        · rintro ⟨z, hz, hh, hp⟩
          exact ⟨z, hz, by omega, hp⟩
        · rintro ⟨z, hz, hh, hp⟩
          refine ⟨z, hz, ?_, hp⟩
          by_contra! hzb
          have hp' := Nat.pow_le_pow_left hzb k
          change b ^ k ≤ z ^ k at hp'
          omega
      · rw [if_neg gt, ih]
        constructor
        · rintro ⟨z, hz, hh, hp⟩
          exact ⟨z, by dsimp [b] at *; omega, hh, hp⟩
        · rintro ⟨z, hz, hh, hp⟩
          refine ⟨z, ?_, hh, hp⟩
          by_contra! hzb
          have hz' := Nat.pow_lt_pow_left hzb (by omega : k ≠ 0)
          omega

/-- Width of every exact intermediate power of an input-width candidate. -/
theorem power_fits {a k L : ℕ} (ha : a < 2 ^ L) (hk : k ≤ L) (hk' : 0 < k) :
    a ^ k < 2 ^ (L * L) := by
  calc
    a ^ k < (2 ^ L) ^ k := Nat.pow_lt_pow_left ha (by omega)
    _ = 2 ^ (L*k) := by rw [pow_mul]
    _ ≤ 2 ^ (L*L) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L hk)

/-- Definition of the finite search driven by the exponent and root counters. -/
def scanPowers (n L : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, k => searchRoot n k L 0 || scanPowers n L fuel (k+1)

theorem scanPowers_iff {n L fuel k : ℕ} (hk : 0 < k) :
    scanPowers n L fuel k = true ↔
      ∃ j, k ≤ j ∧ j < k+fuel ∧ ∃ a, a < 2 ^ L ∧ a ^ j = n := by
  induction fuel generalizing k with
  | zero => simp only [scanPowers, Nat.add_zero, Bool.false_eq_true, false_iff]
            rintro ⟨j, h1, h2, _⟩
            omega
  | succ fuel ih =>
    simp only [scanPowers, Bool.or_eq_true, searchRoot_iff hk, zero_le, true_and,
      zero_add, ih (by omega : 0 < k+1)]
    constructor
    · rintro (⟨a, ha, hn⟩ | ⟨j, hj, hf, a, ha, hn⟩)
      · exact ⟨k, le_rfl, by omega, a, ha, hn⟩
      · exact ⟨j, by omega, by omega, a, ha, hn⟩
    · rintro ⟨j, hj, hf, a, ha, hn⟩
      by_cases heq : j=k
      · exact .inl ⟨a, ha, heq ▸ hn⟩
      · exact .inr ⟨j, by omega, by omega, a, ha, hn⟩

theorem scanPowers_perfect_iff {n : ℕ} (hn : 1 < n) :
    scanPowers n n.size (n.size - 1) 2 = true ↔ Nat.IsPerfectPower n := by
  have hL : 0 < n.size := Nat.size_pos.mpr (by omega)
  rw [scanPowers_iff (by decide : 0 < 2), Nat.isPerfectPower_iff_exists_exponent]
  constructor
  · rintro ⟨k, hk, _, a, _, hp⟩
    have ha : 1 < a := by
      by_contra! hh
      have h := Nat.pow_le_pow_left hh k
      simp only [hp, one_pow] at h
      omega
    have hpow : 2 ^ k ≤ n := hp ▸ Nat.pow_le_pow_left (by omega : 2 ≤ a) k
    refine ⟨k, ?_, (Nat.exists_pow_eq_iff' (by omega)).mp ⟨a,hp⟩⟩
    have hd := (Nat.le_log2 (by omega : n ≠ 0)).mpr hpow
    simpa only [Nat.perfectPowerExponentRange, Finset.mem_Icc] using ⟨hk, hd⟩
  · rintro ⟨k, hk, hp⟩
    have hk0 : 2 ≤ k ∧ k ≤ n.log2 := by
      simpa only [Nat.perfectPowerExponentRange, Finset.mem_Icc] using hk
    let a := Nat.nthRoot k n
    have ha' : a ≤ n := hp ▸ (Nat.le_pow (by omega : 0 < k))
    have hpow : 2 ^ k ≤ n := (Nat.le_log2 (by omega : n ≠ 0)).mp hk0.2
    have hk' : k < n.size := Nat.lt_size.mpr hpow
    exact ⟨k, hk0.1, by omega, a, lt_of_le_of_lt ha' (Nat.lt_size_self n), hp⟩

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Timing (wordValue)
open CRT.BitRAM (bit NaturalWord)

private theorem wordValue_congr {m n : Memory} {a w : ℕ}
    (h : ∀ i < w, n (a+i)=m (a+i)) : wordValue n a w=wordValue m a w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [wordValue,wordValue,ih (fun i hi => h i (by omega)), h w (by omega)]

private theorem wordValue_set_bit (m : Memory) (base width j : ℕ) (value : ℤ)
    (hj : j < width) :
    wordValue (Function.update m (base+j) value) base width =
      wordValue m base width + 2^j * (value - m (base+j)) := by
  induction width with
  | zero => omega
  | succ w ih =>
    by_cases edge : j = w
    · subst j
      have same : wordValue (Function.update m (base+w) value) base w =
          wordValue m base w := by
        apply wordValue_congr
        intro i hi
        exact Function.update_of_ne (by omega : base+i ≠ base+w) ..
      rw [wordValue,wordValue,same,Function.update_self]
      ring
    · have smaller : j < w := by omega
      rw [wordValue,wordValue,ih smaller,Function.update_of_ne (by omega : base+w ≠ base+j)]
      ring

private theorem aligned_bit (a j : ℕ) (aligned : 2 ^ (j+1) ∣ a) : bit a j = 0 := by
  obtain ⟨v,rfl⟩ := aligned
  have h : 0 < 2 ^ j := pow_pos (by decide) _
  rw [pow_succ, mul_assoc]
  simp [bit,Nat.mul_div_cancel_left _ h,Nat.mul_comm 2 v]

theorem set_trial_bit {m : Memory} {base width a j : ℕ} (word : NaturalWord m base width a)
    (hj : j < width) (aligned : 2 ^ (j+1) ∣ a) :
    NaturalWord (Function.update m (base+j) 1) base width (a+2^j) := by
  apply NaturalWord.of_value
  · intro i hi
    by_cases eq : i=j
    · subst i
      simp
    · rw [Function.update_of_ne (by omega : base+i≠base+j)]
      exact word.binary i hi
  · rw [wordValue_set_bit _ _ _ _ _ hj, word.value,word.digits j hj,aligned_bit a j aligned]
    simp

/-- Undoing a rejected trial restores the immutable candidate at every digit. -/
theorem clear_trial_bit {m : Memory} {base width a j : ℕ} (word : NaturalWord m base width a)
    (hj : j < width) (aligned : 2 ^ (j+1) ∣ a) :
    NaturalWord (Function.update (Function.update m (base+j) 1) (base+j) 0) base width a := by
  apply word.transport
  intro i hi
  by_cases eq : i=j
  · subst i
    rw [Function.update_self,word.digits j hj,aligned_bit a j aligned]
  · simp only [Function.update_of_ne (by omega : base+i≠base+j)]

theorem aligned_lower {a j : ℕ} (h : 2^(j+1) ∣ a) : 2^j ∣ a :=
  dvd_trans ⟨2, pow_succ _ _⟩ h

theorem aligned_upper {a j : ℕ} (h : 2^(j+1) ∣ a) : 2^j ∣ a+2^j :=
  Nat.dvd_add (aligned_lower h) dvd_rfl

end AKS.PowerRAM
end

@[expose] public section

namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (InverseWord registerWrite_path bound_at_end)
open ANT.Ch4.TwoSquaresMachine.Assembly (Block)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open AKS.IntProgram
open CRT.BitRAM (NaturalWord)
open CRT.SerialIO (wordCopyCode wordSrc wordDst wordLeft wordControl WordCopyLocated)
open CRT.BinaryMerge

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/- The multiply primitive writes temporary, then the copy replaces the old
power without aliasing the multiplication's addend or the root's digits. -/
abbrev candidatePort := 249
abbrev powerPort := 250
abbrev temporaryPort := 251
abbrev zeroPort := 252
abbrev sizePort := 253
abbrev widePort := 254
abbrev exponentLeft := 255

def ports : MultiplyPorts :=
  ⟨candidatePort, powerPort, temporaryPort, zeroPort, sizePort, widePort⟩

def copyMoves : List (ℕ × ℕ) :=
  [(wordSrc, temporaryPort), (wordDst, powerPort), (wordLeft, widePort)]

def copySetup : Block := controlTape (copyWrites copyMoves)

def multiplierCode (pc : ℕ) : Program :=
  deterministicCode ((configuredMultiplyAdd ports).emit pc) ++
  (deterministicCode (copySetup.emit (pc+68)) ++ wordCopyCode (pc+71))

def repeatedPowerCode (pc : ℕ) : Program :=
  [.branch .eq (reg exponentLeft) (imm 0) (pc+80)] ++
  (multiplierCode (pc+1) ++
  [.arithmetic .add (reg exponentLeft) (imm (-1)) (dst exponentLeft), jump pc])

theorem multiply_prefix_length (pc : ℕ) :
    (deterministicCode ((configuredMultiplyAdd ports).emit pc)).length = 68 := rfl

theorem copySetup_length (pc : ℕ) :
    (deterministicCode (copySetup.emit pc)).length = 3 := rfl

theorem multiplierCode_length (pc : ℕ) : (multiplierCode pc).length = 77 := by
  simp only [multiplierCode,List.length_append,multiply_prefix_length,copySetup_length]
  rfl

theorem repeatedPowerCode_length (pc : ℕ) : (repeatedPowerCode pc).length = 80 := by simp [repeatedPowerCode,multiplierCode_length]

structure PowerLayout where
  candidate : ℕ
  power : ℕ
  temporary : ℕ
  zero : ℕ
  size : ℕ
  wide : ℕ

structure PowerLayout.Valid (p : PowerLayout) (B : ℕ) : Prop where
  candidateLo : 259 ≤ p.candidate
  powerLo : 259 ≤ p.power
  candidateEnd : p.candidate + p.size ≤ p.power
  powerEnd : p.power + p.wide ≤ p.temporary
  temporaryEnd : p.temporary + p.wide ≤ p.zero
  zeroEnd : p.zero + p.wide ≤ B

structure PowerCells (p : PowerLayout) (m : Memory) (a v : ℕ) : Prop where
  candidatePtr : m candidatePort = p.candidate
  powerPtr : m powerPort = p.power
  temporaryPtr : m temporaryPort = p.temporary
  zeroPtr : m zeroPort = p.zero
  width : m sizePort = p.size
  wide : m widePort = p.wide
  candidate : NaturalWord m p.candidate p.size a
  power : NaturalWord m p.power p.wide v
  zero : NaturalWord m p.zero p.wide 0

/-- Changed cells above the arithmetic helper's register file occupy only
the current power and temporary product words. -/
def PowerFrame (p : PowerLayout) (before after : Memory) : Prop :=
  ∀ i, 128 ≤ i → ¬ wordControl i → i ≠ exponentLeft →
    (i < p.power ∨ p.power+p.wide ≤ i) →
    (i < p.temporary ∨ p.temporary+p.wide ≤ i) → after i = before i

private theorem pow_mul_location {P : Program} {pc : ℕ} (loc : Placed P pc (multiplierCode pc)) :
    Occurs P pc (configuredMultiplyAdd ports) ∧
      Occurs P (pc+68) copySetup ∧ WordCopyLocated P (pc+71) := by
  obtain ⟨part, tail⟩ := placed_append loc
  obtain ⟨setup, copy⟩ := placed_append tail
  constructor
  · intro i
    exact part i (by
      simpa only [multiply_prefix_length,show (configuredMultiplyAdd ports).length=68 by rfl] using i.isLt)
  constructor
  · intro i
    simpa only [multiply_prefix_length] using setup i (by
      simpa only [copySetup_length,show copySetup.length=3 by rfl] using i.isLt)
  · intro i
    have h := copy i (by simpa only [show (wordCopyCode (pc+71)).length=6 by rfl] using i.isLt)
    simpa only [multiply_prefix_length,copySetup_length,show pc+68+3=pc+71 by omega] using h

abbrev BinaryHeap (m : Memory) (stop : ℕ) : Prop :=
  ∀ i, 259 ≤ i → i < stop → m i=0 ∨ m i=1

set_option maxHeartbeats 1200000 in
theorem multiply_once (P : Program) (pc B stop : ℕ) (p : PowerLayout) (m : Memory) (a v : ℕ)
    (loc : Placed P pc (multiplierCode pc)) (heap : p.Valid B)
    (cells : PowerCells p m a v) (fit : a * v < 2 ^ p.wide) (safe : StoreBound B m) (bits : BinaryHeap m stop) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+77,out⟩
      (22+26*p.wide+p.size*(12+23*p.wide)) B ∧
      PowerCells p out a (a*v) ∧ out exponentLeft=m exponentLeft ∧ PowerFrame p m out ∧ BinaryHeap out stop := by
  have ⟨mulLoc, setupLoc, copyLoc⟩ := pow_mul_location loc
  have ⟨caLo, powLo, caEnd, powEnd, tempEnd, zeroEnd⟩ := heap
  have geom : MulAddGeometry p.candidate p.power p.temporary p.zero p.size p.wide B :=
    ⟨⟨caLo,powLo,by omega,by omega,by omega,by omega,.inl (by omega),.inl powEnd⟩,
      by omega,zeroEnd,.inr tempEnd⟩
  have powerWord : InverseWord m ports.base p.power p.wide (v:ℤ) :=
    ⟨cells.powerPtr,cells.power.binary,cells.power.value⟩
  have zeroWord : InverseWord m ports.addend p.zero p.wide (0:ℤ) :=
    ⟨cells.zeroPtr,cells.zero.binary,cells.zero.value⟩
  obtain ⟨product,mulTrace,mulWord,mulKeep⟩ := configuredMultiplyAdd_run P pc p.candidate p.power
    p.temporary p.zero p.size p.wide a v 0 B m ports mulLoc
    (by constructor <;> decide) (by decide) geom cells.candidatePtr powerWord cells.temporaryPtr zeroWord
    cells.wide cells.width cells.candidate.digits cells.candidate.fits (by simpa using fit) safe
  let mid := snapshotMemory product copyMoves product
  obtain ⟨setupTrace,setupKeep⟩ := snapshotCopies_run P (pc+68) 249 B copyMoves product setupLoc
    (by change ∀ x ∈ [(246,251),(247,250),(248,254)], x.1 < 249 ∧ 249 ≤ x.2
        decide) (bound_at_end mulTrace)
  have fromReg : mid wordSrc = p.temporary := by
    simpa [mid, snapshotMemory,copyMoves] using (show product temporaryPort = (p.temporary:ℤ) from mulWord.addr)
  have toReg : mid wordDst = p.power := by
    have eq := mulKeep powerPort (by decide) (.inl (by dsimp [powerPort]; omega))
    simpa [mid,snapshotMemory,copyMoves] using eq.trans cells.powerPtr
  have leftReg : mid wordLeft = p.wide := by
    have eq := mulKeep widePort (by decide) (.inl (by dsimp [widePort]; omega))
    simpa [mid,snapshotMemory,copyMoves] using eq.trans cells.wide
  have run71 : BoundedPath P ⟨pc+68,product⟩ ⟨pc+71,mid⟩ 3 B := by
    simpa only [show copyMoves.length=3 by rfl, Nat.add_assoc] using setupTrace
  obtain ⟨out,copyTrace,_,_,_,result,copyKeep⟩ := CRT.SerialIO.word_copy_run P (pc+71)
    p.temporary p.power p.wide B mid copyLoc powLo powEnd (by omega)
    fromReg toReg leftReg (bound_at_end run71)
  have keepSetup (i : ℕ) (hi : ¬wordControl i) : mid i = product i := by
    apply setupKeep
    simpa [copyMoves,wordControl] using hi
  have keep (i : ℕ) (hi : 128 ≤ i) (hc : ¬wordControl i)
      (oPow : i < p.power ∨ p.power+p.wide ≤ i)
      (oTemp : i < p.temporary ∨ p.temporary+p.wide ≤ i) : out i=m i :=
    (copyKeep i hc oPow).trans ((keepSetup i hc).trans (mulKeep i hi oTemp))
  have keepReg (i : ℕ) (lo : 249 ≤ i) (hi : i < 259) : out i=m i := by
    apply keep i (by omega) (by change ¬(i=246 ∨ i=247 ∨ i=248);omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
  have outputWord := NaturalWord.of_value mulWord.bits mulWord.value_eq
  have powered : NaturalWord out p.power p.wide (a*v) := by
    rw [zero_add] at outputWord
    apply outputWord.transport
    intro i hi
    apply (result i hi).trans
    exact keepSetup _ (by
      change ¬(p.temporary+i=246 ∨ p.temporary+i=247 ∨ p.temporary+i=248)
      omega)
  have copied : NaturalWord out p.candidate p.size a := cells.candidate.transport
    (fun i hi => keep _ (by omega) (by
      change ¬(p.candidate+i=246 ∨ p.candidate+i=247 ∨ p.candidate+i=248)
      omega) (.inl (by omega)) (.inl (by omega)))
  have zeroed : NaturalWord out p.zero p.wide 0 := cells.zero.transport
    (fun i _ => keep _ (by omega) (by
      change ¬(p.zero+i=246 ∨ p.zero+i=247 ∨ p.zero+i=248)
      omega) (.inr (by omega)) (.inr (by omega)))
  have rode := boundedPath_trans mulTrace (boundedPath_trans run71 copyTrace)
  refine ⟨out,?_,⟨?_,?_,?_,?_,?_,?_,copied,powered,zeroed⟩,keepReg _ (by decide) (by decide),?_,?_⟩
  · have idx : pc+71+6=pc+77 := by omega
    rw [idx] at rode
    exact boundedPath_mono rode (by omega)
  · exact (keepReg _ (by decide) (by decide)).trans cells.candidatePtr
  · exact (keepReg _ (by decide) (by decide)).trans cells.powerPtr
  · exact (keepReg _ (by decide) (by decide)).trans cells.temporaryPtr
  · exact (keepReg _ (by decide) (by decide)).trans cells.zeroPtr
  · exact (keepReg _ (by decide) (by decide)).trans cells.width
  · exact (keepReg _ (by decide) (by decide)).trans cells.wide
  · intro i hi hc _ h1 h2
    exact keep i hi hc h1 h2
  · intro i hi hStop
    have hc : ¬wordControl i := by change ¬(i=246 ∨ i=247 ∨ i=248);omega
    by_cases inPow : p.power ≤ i ∧ i < p.power+p.wide
    · obtain ⟨j,hj,label⟩ : ∃ j<p.wide, i=p.power+j :=
        ⟨i-p.power,by omega,by omega⟩
      rw [label]
      exact powered.binary j hj
    have outside : i < p.power ∨ p.power+p.wide ≤ i := by omega
    by_cases inTmp : p.temporary ≤ i ∧ i < p.temporary+p.wide
    · obtain ⟨j,hj,label⟩ : ∃ j<p.wide, i=p.temporary+j :=
        ⟨i-p.temporary,by omega,by omega⟩
      rw [copyKeep i hc outside,keepSetup i hc,label]
      exact outputWord.binary j hj
    rw [keep i (by omega) hc outside (by omega)]
    exact bits i hi hStop

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path bound_at_end)
open AKS.IntProgram

private theorem repeated_sites {P : Program} {pc : ℕ} (loc : Placed P pc (repeatedPowerCode pc)) :
    P.getD pc .halt=.branch .eq (reg exponentLeft) (imm 0) (pc+80) ∧
    Placed P (pc+1) (multiplierCode (pc+1)) ∧
    P.getD (pc+78) .halt=.arithmetic .add (reg exponentLeft) (imm (-1)) (dst exponentLeft) ∧
    P.getD (pc+79) .halt=jump pc := by
  unfold repeatedPowerCode at loc
  obtain ⟨one,more⟩ := placed_append loc
  obtain ⟨mul,loop⟩ := placed_append more
  change Placed P (pc+1) (multiplierCode (pc+1)) at mul
  have at0 := one 0 (by change 0 < 1; decide)
  have at1 := loop 0 (by change 0 < 2; decide)
  have at2 := loop 1 (by change 1 < 2; decide)
  change _ = Instruction.branch .eq (reg exponentLeft) (imm 0) (pc+80) at at0
  change _ = Instruction.arithmetic .add (reg exponentLeft) (imm (-1)) (dst exponentLeft) at at1
  change _ = jump pc at at2
  exact ⟨by simpa only [Nat.add_zero] using at0,mul,
    by simpa only [List.length_singleton,multiplierCode_length,Nat.add_zero,
      show pc+1+77=pc+78 by omega] using at1,
    by simpa only [List.length_singleton,multiplierCode_length,
      show pc+1+77+1=pc+79 by omega] using at2⟩

def multiplyTime (p : PowerLayout) : ℕ :=
  22+26*p.wide+p.size*(12+23*p.wide)

def powerTime (p : PowerLayout) (remaining : ℕ) : ℕ :=
  1 + remaining * (multiplyTime p + 3)

set_option maxHeartbeats 1500000 in
theorem repeated_power_run (P : Program) (pc B stop : ℕ) (p : PowerLayout) (a used remaining : ℕ)
    (m : Memory) (located : Placed P pc (repeatedPowerCode pc))
    (layout : p.Valid B) (width_eq : p.wide=p.size*p.size)
    (count_fit : used+remaining ≤ p.size) (count : m exponentLeft=(remaining:ℤ))
    (cells : PowerCells p m a (a^used)) (safe : StoreBound B m) (bits : BinaryHeap m stop) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+80,out⟩ (powerTime p remaining) B ∧
      PowerCells p out a (a^(used+remaining)) ∧
      PowerFrame p m out ∧ BinaryHeap out stop := by
  obtain ⟨head,stepAt,decAt,againAt⟩ := repeated_sites located
  induction remaining generalizing used m with
  | zero =>
    have zeroRead : ANTLocal.IntRAM.read m (reg exponentLeft)=some 0 :=
      congrArg some count
    have leave := branch_path head zeroRead rfl safe
    have leave' : BoundedPath P ⟨pc,m⟩ ⟨pc+80,m⟩ (powerTime p 0) B  := by
      simpa [comparison,powerTime] using leave
    exact ⟨m,leave',by simpa only [Nat.add_zero] using cells,fun _ _ _ _ _ _ => rfl,bits⟩
  | succ remaining ih =>
    have positive : (remaining:ℤ)+1 ≠ 0 := by omega
    have go : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
      simpa [comparison,positive] using
        (branch_path head (show ANTLocal.IntRAM.read m (reg exponentLeft)=
          some ((remaining:ℤ)+1) by
            change some (m exponentLeft)=some ((remaining:ℤ)+1)
            rw [count]
            norm_cast) rfl safe)
    have power_fit : a*a^used < 2^p.wide := by
      rw [←pow_succ',width_eq]
      exact power_fits cells.candidate.fits (by omega) (by omega)
    obtain ⟨t,one,next,remain,frame,heap_after⟩ :=
      multiply_once P (pc+1) B stop p m a (a^used) stepAt layout cells power_fit (bound_at_end go) bits
    have move : BoundedPath P ⟨pc+1,m⟩ ⟨pc+78,t⟩ (multiplyTime p) B := by
      simpa only [show pc+1+77=pc+78 by omega, multiplyTime] using one
    let u := Function.update t exponentLeft (remaining:ℤ)
    have rt : t exponentLeft = ((remaining+1:ℕ):ℤ) := remain.trans count
    have reduce : BoundedPath P ⟨pc+78,t⟩ ⟨pc+79,u⟩ 1 B := by
      apply registerWrite_path decAt (x:=((remaining+1:ℕ):ℤ)) (y:=(-1:ℤ))
      · exact congrArg some rt
      · rfl
      · simp [arithmetic]
      · rfl
      · exact bound_at_end move
      · have h := bound_at_end move exponentLeft
        change (t exponentLeft).natAbs ≤ B at h
        rw [rt,Int.natAbs_natCast] at h
        simpa only [Int.natAbs_natCast] using (show remaining ≤ B by omega)
    have reset := jump_path againAt (bound_at_end reduce)
    have pass : BoundedPath P ⟨pc,m⟩ ⟨pc,u⟩ (multiplyTime p+3) B :=
      boundedPath_mono (boundedPath_trans go (boundedPath_trans move
        (boundedPath_trans reduce reset))) (by omega)
    have high (i : ℕ) (hi : i≠exponentLeft) : u i=t i := Function.update_of_ne hi ..
    have nextCells : PowerCells p u a (a^(used+1)) := by
      rw [pow_succ']
      have ⟨c,r,t,z,w,W,ca,pw,ze⟩ := next
      have geom : 259 ≤ p.zero ∧ 259 ≤ p.temporary := by
        have e := layout.powerEnd
        have e' := layout.temporaryEnd
        have b := layout.powerLo
        omega
      exact ⟨(high _ (by decide)).trans c,(high _ (by decide)).trans r,
        (high _ (by decide)).trans t,(high _ (by decide)).trans z,(high _ (by decide)).trans w,
        (high _ (by decide)).trans W,ca.transport (fun i _ => high _ (by
          have h := layout.candidateLo
          change p.candidate+i ≠ 255
          omega)),pw.transport (fun i _ => high _ (by
          have h := layout.powerLo
          change p.power+i ≠ 255
          omega)),ze.transport (fun i _ => high _ (by change p.zero+i ≠ 255; omega))⟩
    have binary : BinaryHeap u stop := by
      intro i lo hi
      rw [high i (by change i≠255; omega)]
      exact heap_after i lo hi
    obtain ⟨out,rest,ready,restFrame,done⟩ := ih (used+1) u (by omega)
      (by simp [u]) nextCells (bound_at_end pass) binary
    have total := boundedPath_trans pass rest
    refine ⟨out,?_,?_,?_,done⟩
    · exact boundedPath_mono total (by simp only [powerTime,Nat.succ_mul]; omega)
    · simpa only [show used+1+remaining = used+(remaining+1) by omega] using ready
    · intro i lo c h o1 o2
      exact (restFrame i lo c h o1 o2).trans ((high i h).trans (frame i lo c h o1 o2))

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path bound_at_end)
open AKS.IntProgram
open CRT.SerialIO (clearCursor sourceSize wipeCode WipeLocated)

def clearCode (pc sr wr : ℕ) : Program :=
  [assign (reg sr) clearCursor,
   .arithmetic .add (reg sr) (reg wr) (dst sourceSize),
   .arithmetic .add (reg sourceSize) (imm (-1)) (dst sourceSize)] ++ wipeCode (pc+3)

theorem clearCode_length (pc sr wr : ℕ) : (clearCode pc sr wr).length=7 := rfl

set_option maxHeartbeats 1000000 in
theorem clear_run (P : Program) (pc sr wr a w B : ℕ) (m : Memory)
    (loc : Placed P pc (clearCode pc sr wr)) (aLo : 259 ≤ a)
    (cap : a+w≤B) (srFresh : sr≠clearCursor) (wrFresh : wr≠clearCursor)
    (aReg : m sr=(a:ℤ)) (wReg : m wr=(w:ℤ)) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+7,out⟩ (4+4*w) B ∧
      (∀ i<w, out (a+i)=0) ∧
      (∀ i, i ≠ clearCursor → i ≠ sourceSize → (i < a ∨ a+w ≤ i) → out i=m i) := by
  unfold clearCode at loc
  obtain ⟨pre,code⟩ := placed_append loc
  have clearAt : WipeLocated P (pc+3) := fun j => code j (by change j.val < 4; exact j.isLt)
  have at0 : P.getD pc .halt=assign (reg sr) clearCursor := by
    have h := pre 0 (by change 0 < 3; decide)
    change P.getD (pc+0) .halt=assign (reg sr) clearCursor at h
    exact h
  have at1 : P.getD (pc+1) .halt=.arithmetic .add (reg sr) (reg wr) (dst sourceSize) :=
    pre 1 (by change 1 < 3; decide)
  have at2 : P.getD (pc+2) .halt=.arithmetic .add (reg sourceSize) (imm (-1)) (dst sourceSize) :=
    pre 2 (by change 2 < 3; decide)
  let m0 := Function.update m clearCursor (a:ℤ)
  let m1 := Function.update m0 sourceSize ((a+w:ℕ):ℤ)
  let m2 := Function.update m1 sourceSize ((a+w-1:ℕ):ℤ)
  have q0 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m0⟩ 1 B :=
    assign_path at0 (congrArg some aReg) safe (by simpa using show a≤B by omega)
  have q1 : BoundedPath P ⟨pc+1,m0⟩ ⟨pc+2,m1⟩ 1 B := by
    apply registerWrite_path at1 (x:=(a:ℤ)) (y:=(w:ℤ))
    · exact congrArg some ((Function.update_of_ne srFresh ..).trans aReg)
    · exact congrArg some ((Function.update_of_ne wrFresh ..).trans wReg)
    · simp [arithmetic]
    · rfl
    · exact bound_at_end q0
    · simpa only [Int.natAbs_natCast] using cap
  have q2 : BoundedPath P ⟨pc+2,m1⟩ ⟨pc+3,m2⟩ 1 B := by
    apply registerWrite_path at2 (x:=((a+w:ℕ):ℤ)) (y:=(-1:ℤ))
    · show some (m1 sourceSize)=_
      simp [m1]
    · rfl
    · rw [Int.natCast_sub (by omega : 1 ≤ a+w)]
      simp [arithmetic]
      ring
    · rfl
    · exact bound_at_end q1
    · simpa only [Int.natAbs_natCast] using show a+w-1≤B by omega
  have cursor : m2 clearCursor=(a:ℤ) := by simp [m2,m1,m0,sourceSize,clearCursor]
  have stop : m2 sourceSize=((a+w-1:ℕ):ℤ) := by simp [m2]
  obtain ⟨out,cleared,bits,keep⟩ := CRT.SerialIO.wipe_run P (pc+3) a (a+w-1) B m2
    clearAt aLo cursor stop (by omega) (bound_at_end q2)
  have path := boundedPath_trans q0 (boundedPath_trans q1 (boundedPath_trans q2 cleared))
  refine ⟨out,?_,fun i hi => bits _ (by omega) (by omega),?_⟩
  · simp only [show pc+3+4=pc+7 by omega,show a+w-1+1-a=w by omega] at path
    exact boundedPath_mono path (by omega)
  · intro i c s o
    exact (keep i c (by rcases o with h|h <;> omega)).trans <| by
      simp only [m2,m1,m0,Function.update_of_ne c,Function.update_of_ne s]

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path bound_at_end)
open ANT.Ch4.TwoSquaresMachine.Timing (highestDifference highestDifference_spec)
open AKS.IntProgram
open CRT.BitRAM (NaturalWord)

abbrev cmpRemaining := 150
abbrev cmpA := 151
abbrev cmpB := 152

def compareCode (pc ar br less equal greater : ℕ) : Program :=
  [.branch .eq (reg cmpRemaining) (imm 0) equal,
    .arithmetic .add (reg cmpRemaining) (imm (-1)) (dst cmpRemaining),
    .arithmetic .add (reg ar) (reg cmpRemaining) (dst cmpA),
    .arithmetic .add (reg br) (reg cmpRemaining) (dst cmpB),
    .branch .lt (ind cmpA) (ind cmpB) less,
    .branch .gt (ind cmpA) (ind cmpB) greater,
    jump pc]

def compareDest (z : ℤ) (less equal greater : ℕ) : ℕ :=
  if z < 0 then less else if z = 0 then equal else greater

set_option maxHeartbeats 1300000 in
theorem compare_bits_run (P : Program) (pc ar br a b j B less equal greater : ℕ)
    (m : Memory) (loc : Placed P pc (compareCode pc ar br less equal greater))
    (alo : 259 ≤ a) (blo : 259 ≤ b) (acap : a+j ≤ B) (bcap : b+j ≤ B)
    (arFresh : ar ≠ cmpRemaining ∧ ar ≠ cmpA ∧ ar ≠ cmpB)
    (brFresh : br ≠ cmpRemaining ∧ br ≠ cmpA ∧ br ≠ cmpB)
    (aPtr : m ar = (a:ℤ)) (bPtr : m br = (b:ℤ)) (count : m cmpRemaining = (j:ℤ))
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩
      ⟨compareDest (highestDifference m a b j) less equal greater,out⟩ (1+7*j) B ∧
      ∀ i, i ≠ cmpRemaining → i ≠ cmpA → i ≠ cmpB → out i = m i := by
  have at0 : P.getD pc .halt=.branch .eq (reg cmpRemaining) (imm 0) equal := by
    have h := loc 0 (by change 0 < 7; decide)
    change P.getD (pc+0) .halt=.branch .eq (reg cmpRemaining) (imm 0) equal at h
    exact h
  have at1 : P.getD (pc+1) .halt=.arithmetic .add (reg cmpRemaining) (imm (-1)) (dst cmpRemaining) :=
    loc 1 (by change 1 < 7; decide)
  have at2 : P.getD (pc+2) .halt=.arithmetic .add (reg ar) (reg cmpRemaining) (dst cmpA) :=
    loc 2 (by change 2 < 7; decide)
  have at3 : P.getD (pc+3) .halt=.arithmetic .add (reg br) (reg cmpRemaining) (dst cmpB) :=
    loc 3 (by change 3 < 7; decide)
  have at4 : P.getD (pc+4) .halt=.branch .lt (ind cmpA) (ind cmpB) less :=
    loc 4 (by change 4 < 7; decide)
  have at5 : P.getD (pc+5) .halt=.branch .gt (ind cmpA) (ind cmpB) greater :=
    loc 5 (by change 5 < 7; decide)
  have at6 : P.getD (pc+6) .halt=jump pc :=
    loc 6 (by change 6 < 7; decide)
  induction j generalizing m with
  | zero =>
    use m
    refine ⟨?_,fun _ _ _ _ => rfl⟩
    simpa [highestDifference,compareDest,comparison] using
      branch_path at0 (show ANTLocal.IntRAM.read m (reg cmpRemaining)=some 0 from
        congrArg some count) rfl safe
  | succ j ih =>
    let t1 := Function.update m cmpRemaining (j:ℤ)
    let t2 := Function.update t1 cmpA ((a+j:ℕ):ℤ)
    let t3 := Function.update t2 cmpB ((b+j:ℕ):ℤ)
    have positive : (j:ℤ)+1 ≠ 0 := by omega
    have go : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
      simpa [comparison,positive] using
        branch_path at0 (show ANTLocal.IntRAM.read m (reg cmpRemaining)=some ((j:ℤ)+1) by
          change some (m cmpRemaining)=some ((j:ℤ)+1)
          rw [count]
          norm_cast) rfl safe
    have dec : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,t1⟩ 1 B := by
      apply registerWrite_path at1 (x:=((j+1:ℕ):ℤ)) (y:=(-1:ℤ))
      · exact congrArg some count
      · rfl
      · simp [arithmetic]
      · rfl
      · exact safe
      · simpa only [Int.natAbs_natCast] using (show j ≤ B by omega)
    have getA : BoundedPath P ⟨pc+2,t1⟩ ⟨pc+3,t2⟩ 1 B := by
      apply registerWrite_path at2 (x:=(a:ℤ)) (y:=(j:ℤ))
      · exact congrArg some (by simpa [t1,Function.update_of_ne arFresh.1] using aPtr)
      · exact congrArg some (by simp [t1])
      · simp [arithmetic]
      · rfl
      · exact bound_at_end dec
      · simpa only [Int.natAbs_natCast] using (show a+j ≤ B by omega)
    have getB : BoundedPath P ⟨pc+3,t2⟩ ⟨pc+4,t3⟩ 1 B := by
      apply registerWrite_path at3 (x:=(b:ℤ)) (y:=(j:ℤ))
      · have eq : t2 br=(b:ℤ) :=
          (Function.update_of_ne brFresh.2.1 _ _).trans
            ((Function.update_of_ne brFresh.1 _ _).trans bPtr)
        exact congrArg some eq
      · exact congrArg some (by simp [t1,t2,cmpRemaining,cmpA])
      · simp [arithmetic]
      · rfl
      · exact bound_at_end getA
      · simpa only [Int.natAbs_natCast] using (show b+j ≤ B by omega)
    have movements := boundedPath_trans go (boundedPath_trans dec (boundedPath_trans getA getB))
    have keep (i : ℕ) (c : i ≠ cmpRemaining) (p : i ≠ cmpA) (q : i ≠ cmpB) : t3 i=m i := by
      simp only [t1,t2,t3,Function.update_of_ne c,Function.update_of_ne p,Function.update_of_ne q]
    have data (i : ℕ) (lo : 259 ≤ i) : t3 i=m i := by
      exact keep i (by change i≠150;omega) (by change i≠151;omega)
        (by change i≠152;omega)
    have readA : ANTLocal.IntRAM.read t3 (ind cmpA)=some (m (a+j)) := by
      exact (indirect_read (i:=a+j) (by simp [t3,t2,cmpA,cmpB])).trans
        (congrArg some (data _ (by omega)))
    have readB : ANTLocal.IntRAM.read t3 (ind cmpB)=some (m (b+j)) := by
      exact (indirect_read (i:=b+j) (by simp [t3])).trans (congrArg some (data _ (by omega)))
    have lessTest := branch_path at4 readA readB (bound_at_end movements)
    by_cases hlt : m (a+j) < m (b+j)
    · have nEq : m (a+j) ≠ m (b+j) := ne_of_lt hlt
      have neg : m (a+j) - m (b+j) < 0 := sub_neg.mpr hlt
      have take : BoundedPath P ⟨pc+4,t3⟩ ⟨less,t3⟩ 1 B := by simpa [comparison,hlt] using lessTest
      refine ⟨t3,?_,keep⟩
      rw [highestDifference,if_neg nEq,compareDest,if_pos neg]
      exact boundedPath_mono (boundedPath_trans movements take) (by omega)
    have noLess : BoundedPath P ⟨pc+4,t3⟩ ⟨pc+5,t3⟩ 1 B := by
      simpa [comparison,hlt] using lessTest
    have moreTest := branch_path at5 readA readB (bound_at_end noLess)
    by_cases hgt : m (b+j) < m (a+j)
    · have nEq : m (a+j) ≠ m (b+j) := ne_of_gt hgt
      have pos : 0 < m (a+j) - m (b+j) := sub_pos.mpr hgt
      have take : BoundedPath P ⟨pc+5,t3⟩ ⟨greater,t3⟩ 1 B := by
        simpa [comparison,hgt] using moreTest
      refine ⟨t3,?_,keep⟩
      rw [highestDifference,if_neg nEq,compareDest,if_neg (not_lt.mpr pos.le),if_neg (ne_of_gt pos)]
      exact boundedPath_mono (boundedPath_trans movements (boundedPath_trans noLess take)) (by omega)
    have noMore : BoundedPath P ⟨pc+5,t3⟩ ⟨pc+6,t3⟩ 1 B := by
      simpa [comparison,hgt] using moreTest
    have again := jump_path at6 (bound_at_end noMore)
    have eq : m (a+j)=m (b+j) := by omega
    have same (t : ℕ) : highestDifference t3 a b t = highestDifference m a b t := by
      induction t with
      | zero => rfl
      | succ t h => simp [highestDifference,data _ (by omega : 259 ≤ a+t),
          data _ (by omega : 259 ≤ b+t),h]
    obtain ⟨out,rest,kept⟩ := ih t3 (by omega) (by omega)
      ((keep ar arFresh.1 arFresh.2.1 arFresh.2.2).trans aPtr)
      ((keep br brFresh.1 brFresh.2.1 brFresh.2.2).trans bPtr)
      (by simp [t3,t2,t1,cmpRemaining,cmpA,cmpB]) (bound_at_end again)
    refine ⟨out,?_,fun i c p q => (kept i c p q).trans (keep i c p q)⟩
    rw [highestDifference,if_pos eq]
    rw [same] at rest
    exact boundedPath_mono (boundedPath_trans movements (boundedPath_trans noLess
      (boundedPath_trans noMore (boundedPath_trans again rest)))) (by omega)

theorem compare_words_run (P : Program) (pc ar br a b w x y B less equal greater : ℕ)
    (m : Memory) (loc : Placed P pc (compareCode pc ar br less equal greater))
    (alo : 259 ≤ a) (blo : 259 ≤ b) (acap : a+w ≤ B) (bcap : b+w ≤ B)
    (arFresh : ar ≠ cmpRemaining ∧ ar ≠ cmpA ∧ ar ≠ cmpB)
    (brFresh : br ≠ cmpRemaining ∧ br ≠ cmpA ∧ br ≠ cmpB)
    (aPtr : m ar = (a:ℤ)) (bPtr : m br = (b:ℤ)) (count : m cmpRemaining = (w:ℤ))
    (xWord : NaturalWord m a w x) (yWord : NaturalWord m b w y) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩
      ⟨if x<y then less else if x=y then equal else greater,out⟩ (1+7*w) B ∧
      ∀ i, i ≠ cmpRemaining → i ≠ cmpA → i ≠ cmpB → out i = m i := by
  have ⟨below,identical⟩ := highestDifference_spec m a b w xWord.binary yWord.binary
  rw [xWord.value,yWord.value] at below identical
  obtain ⟨out,trace,keep⟩ :=
    compare_bits_run P pc ar br a b w B less equal greater m loc alo blo acap bcap
      arFresh brFresh aPtr bPtr count safe
  refine ⟨out,?_,keep⟩
  simpa only [compareDest,below,identical,Int.ofNat_lt,Int.natCast_inj] using trace

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open AKS.IntProgram

abbrev savedBase := 128
abbrev savedLength := 129
abbrev savedWork := 130
abbrev savedOrder := 131
abbrev padStart := 132
abbrev padLength := 133
abbrev trialCursor := 134
abbrev trialPointer := 135
abbrev powerExponent := 136

def addWrite (d x y : ℕ) : CRT.BinaryMerge.ControlWrite :=
  ⟨d,.add,reg x,reg y⟩

def setupWrites : List CRT.BinaryMerge.ControlWrite :=
  [.copy savedBase inputBaseReg,
   .copy savedLength inputLengthReg,
   .copy savedWork workBaseReg,
   .copy savedOrder orderBoundReg,
   .copy sizePort savedLength,
   ⟨widePort,.mul,reg savedLength,reg savedLength⟩,
   addWrite candidatePort savedWork widePort,
   addWrite powerPort candidatePort widePort,
   addWrite temporaryPort powerPort widePort,
   addWrite zeroPort temporaryPort widePort,
   addWrite padStart savedBase savedLength,
   ⟨padLength,.sub,reg widePort,reg savedLength⟩,
   .literal powerExponent 2]

def powerSetup : Program := setupWrites.map CRT.BinaryMerge.ControlWrite.instruction

def storeBit (ptr : ℕ) (b : ℤ) : Instruction :=
  .arithmetic .add (imm b) (imm 0) (.indirect ptr)

def powerExit (target : ℕ) : Program :=
  [assign (reg savedBase) inputBaseReg,
   assign (reg savedLength) inputLengthReg,
   assign (reg savedWork) workBaseReg,
   assign (reg savedOrder) orderBoundReg, jump target]

def exponentHead (pc : ℕ) : Program :=
  [.branch .gt (reg powerExponent) (reg sizePort) (pc+146)] ++
  (clearCode (pc+28) candidatePort sizePort ++ [assign (reg sizePort) trialCursor])

def rootHead (pc : ℕ) : Program :=
  [.branch .eq (reg trialCursor) (imm 0) (pc+139),
   .arithmetic .add (reg trialCursor) (imm (-1)) (dst trialCursor),
   .arithmetic .add (reg candidatePort) (reg trialCursor) (dst trialPointer),
   storeBit trialPointer 1]

def evaluateTrial (pc : ℕ) : Program :=
  clearCode (pc+40) powerPort widePort ++
  ([storeBit powerPort 1, assign (reg powerExponent) exponentLeft] ++
  (repeatedPowerCode (pc+49) ++
  ([assign (reg widePort) cmpRemaining] ++
  compareCode (pc+130) powerPort savedBase (pc+36) (pc+141) (pc+137))))

def nextTrial (pc : ℕ) : Program := [storeBit trialPointer 0, jump (pc+36)]
def nextExponent (pc : ℕ) : Program :=
  [.arithmetic .add (reg powerExponent) (imm 1) (dst powerExponent), jump (pc+27)]

/-- The perfect-power part of AKS uses six length-`L²` regions following
the saved input, plus registers below 259. The two external exits adopt the
caller's instruction addresses. -/
def powerStageCode (pc reject next : ℕ) : Program :=
  powerSetup ++
  (clearCode (pc+13) padStart padLength ++
  (clearCode (pc+20) zeroPort widePort ++
  (exponentHead pc ++
  (rootHead pc ++
  (evaluateTrial pc ++
  (nextTrial pc ++
  (nextExponent pc ++
  (powerExit reject ++ powerExit next))))))))

theorem setup_length : powerSetup.length=13 := rfl

theorem exponentHead_length (pc : ℕ) : (exponentHead pc).length=9 := by
  simp only [exponentHead,List.length_append,clearCode_length,List.length_singleton]

theorem evaluateTrial_length (pc : ℕ) : (evaluateTrial pc).length = 97 := by
  simp [evaluateTrial,clearCode_length,repeatedPowerCode_length,compareCode]

theorem powerStageCode_length (pc reject next : ℕ) : (powerStageCode pc reject next).length=151 := by
  simp only [powerStageCode,List.length_append,setup_length,evaluateTrial_length,
    exponentHead_length,clearCode_length]
  rfl

def layout (n : ℕ) : PowerLayout :=
  let L := n.size
  let w := L*L
  let a := workBase L+w
  ⟨a,a+w,a+2*w,a+3*w,L,w⟩

theorem layout_valid (n B : ℕ) (Lpos : 0 < n.size)
    (room : workBase n.size+5*(n.size*n.size) ≤ B) : (layout n).Valid B := by
  have h : n.size ≤ n.size*n.size := by
    simpa using Nat.mul_le_mul_left n.size (show 1≤n.size by omega)
  unfold layout workBase inputBase at *
  constructor <;> dsimp <;> omega

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path bound_at_end)
open AKS.IntProgram
open CRT.BitRAM (NaturalWord)
open CRT.SerialIO (clearCursor sourceSize wordControl)

def compareNext (pc z n : ℕ) : ℕ :=
  if z<n then pc+36 else if z=n then pc+141 else pc+137

def coreFrame (p : PowerLayout) (before after : Memory) : Prop :=
  ∀ i, 128 ≤ i → ¬wordControl i →
    i ≠ exponentLeft → i ≠ clearCursor → i ≠ sourceSize →
    i ≠ cmpRemaining → i ≠ cmpA → i ≠ cmpB →
    (i < p.power ∨ p.power+p.wide ≤ i) →
    (i < p.temporary ∨ p.temporary+p.wide ≤ i) → after i=before i

private theorem trial_sites {P : Program} {pc : ℕ} (loc : Placed P (pc+40) (evaluateTrial pc)) :
    Placed P (pc+40) (clearCode (pc+40) powerPort widePort) ∧
    P.getD (pc+47) .halt=storeBit powerPort 1 ∧
    P.getD (pc+48) .halt=assign (reg powerExponent) exponentLeft ∧
    Placed P (pc+49) (repeatedPowerCode (pc+49)) ∧
    P.getD (pc+129) .halt=assign (reg widePort) cmpRemaining ∧
    Placed P (pc+130) (compareCode (pc+130) powerPort savedBase (pc+36) (pc+141) (pc+137)) := by
  unfold evaluateTrial at loc
  obtain ⟨cle,more⟩ := placed_append loc
  simp only [clearCode_length,show pc+40+7=pc+47 by omega] at more
  obtain ⟨setup,more⟩ := placed_append more
  change Placed P (pc+47+2) _ at more
  rw [show pc+47+2=pc+49 by omega] at more
  obtain ⟨loop,more⟩ := placed_append more
  simp only [repeatedPowerCode_length,show pc+49+80=pc+129 by omega] at more
  obtain ⟨setupCompare,compare⟩ := placed_append more
  have one := setup 0 (by change 0<2;decide)
  change P.getD (pc+47+0) .halt=storeBit powerPort 1 at one
  have set := setupCompare 0 (by change 0<1;decide)
  change P.getD (pc+129+0) .halt=assign (reg widePort) cmpRemaining at set
  exact ⟨cle,by simpa only [Nat.add_zero] using one,setup 1 (by change 1<2;decide),
    loop,by simpa only [Nat.add_zero] using set,
    by simpa only [List.length_singleton,show pc+129+1=pc+130 by omega] using compare⟩

theorem store_bit {P : Program} {pc r a B : ℕ} {m : Memory} {b : ℤ}
    (loc : P.getD pc .halt=storeBit r b) (ptr : m r=(a:ℤ))
    (safe : StoreBound B m) (small : b.natAbs≤B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m a b⟩ 1 B := by
  apply registerWrite_path loc (x:=b) (y:=0)
  · rfl
  · rfl
  · simp [arithmetic]
  · exact indirect_address ptr
  · exact safe
  · exact small

structure TrialReady (m : Memory) (p : PowerLayout) (NBase n a e : ℕ) : Prop where
  candidatePtr : m candidatePort = p.candidate
  powerPtr : m powerPort = p.power
  temporaryPtr : m temporaryPort = p.temporary
  zeroPtr : m zeroPort = p.zero
  width : m sizePort = p.size
  wide : m widePort = p.wide
  inputPtr : m savedBase = NBase
  exponent : m powerExponent = e
  candidate : NaturalWord m p.candidate p.size a
  zero : NaturalWord m p.zero p.wide 0
  target : NaturalWord m NBase p.wide n

set_option maxHeartbeats 1700000 in
theorem evaluate_trial_run (P : Program) (pc n a e B stop NBase : ℕ) (p : PowerLayout)
    (m : Memory) (loc : Placed P (pc+40) (evaluateTrial pc)) (geometry : p.Valid B)
    (inputLo : 259 ≤ NBase) (inside : NBase+p.wide ≤ p.candidate)
    (width_eq : p.wide = p.size*p.size) (width_pos : 0 < p.wide)
    (exponentCap : e ≤ p.size) (ready : TrialReady m p NBase n a e)
    (safe : StoreBound B m) (heap : BinaryHeap m stop) :
    ∃ out, BoundedPath P ⟨pc+40,m⟩ ⟨compareNext pc (a^e) n,out⟩
      (16 + 11*p.wide + powerTime p e) B ∧ BinaryHeap out stop ∧ coreFrame p m out := by
  have ⟨clearLoc,oneLoc,expLoc,loopLoc,setCmp,cmpLoc⟩ := trial_sites loc
  have ⟨caLo,powLo,caEnd,powEnd,tempEnd,zeroEnd⟩ := geometry
  obtain ⟨cleared,cle,cleared_zero,clearKeep⟩ := clear_run P (pc+40) powerPort widePort
    p.power p.wide B m clearLoc powLo (by omega) (by decide) (by decide)
    ready.powerPtr ready.wide safe
  let u := Function.update cleared p.power 1
  let v := Function.update u exponentLeft (e:ℤ)
  have shape0 : BoundedPath P ⟨pc+40,m⟩ ⟨pc+47,cleared⟩ (4+4*p.wide) B := by
    simpa only [show pc+40+7=pc+47 by omega] using cle
  have keepLow (i : ℕ) (lo : i<259) (c : i≠clearCursor) (s : i≠sourceSize) : cleared i=m i :=
    clearKeep i c s (.inl (by omega))
  have one : BoundedPath P ⟨pc+47,cleared⟩ ⟨pc+48,u⟩ 1 B := by
    apply store_bit oneLoc ((keepLow _ (by decide) (by decide) (by decide)).trans ready.powerPtr)
      (bound_at_end shape0)
    change 1≤B
    omega
  have prepareCount : BoundedPath P ⟨pc+48,u⟩ ⟨pc+49,v⟩ 1 B := by
    have same : u powerExponent = (e:ℤ) := by
      exact (Function.update_of_ne (by change 136≠p.power;omega) _ _).trans
        ((keepLow _ (by decide) (by decide) (by decide)).trans ready.exponent)
    exact assign_path expLoc (congrArg some same) (bound_at_end one)
      (by simpa only [Int.natAbs_natCast] using show e≤B by omega)
  have keepPrep (i : ℕ) (e : i ≠ exponentLeft) (c : i ≠ clearCursor) (s : i ≠ sourceSize)
      (pAway : i < p.power ∨ p.power+p.wide ≤ i) : v i=m i := by
    have hp : i ≠ p.power := by rcases pAway with h|h <;> omega
    simp only [v,u,Function.update_of_ne e,Function.update_of_ne hp,clearKeep i c s pAway]
  have keepReg (i : ℕ) (hi : i < 259) (e : i ≠ exponentLeft)
      (c : i ≠ clearCursor) (s : i ≠ sourceSize) : v i=m i :=
    keepPrep _ e c s (.inl (by omega))
  have keepData (i : ℕ) (hi : 259 ≤ i) (o : i < p.power ∨ p.power+p.wide ≤ i) : v i=m i :=
    keepPrep i (by change i≠255;omega) (by change i≠203;omega) (by change i≠209;omega) o
  have powerWord : NaturalWord v p.power p.wide 1 := by
    have init := NaturalWord.zero cleared_zero
    have oneV := set_trial_bit (j:=0) init width_pos (Nat.dvd_zero _)
    apply oneV.transport
    intro i hi
    simp only [Nat.add_zero] at *
    exact Function.update_of_ne (by change p.power+i≠255;omega) ..
  have cells : PowerCells p v a (a^0) := by
    rw [pow_zero]
    exact ⟨(keepReg _ (by decide) (by decide) (by decide) (by decide)).trans ready.candidatePtr,
       (keepReg _ (by decide) (by decide) (by decide) (by decide)).trans ready.powerPtr,
       (keepReg _ (by decide) (by decide) (by decide) (by decide)).trans ready.temporaryPtr,
       (keepReg _ (by decide) (by decide) (by decide) (by decide)).trans ready.zeroPtr,
       (keepReg _ (by decide) (by decide) (by decide) (by decide)).trans ready.width,
       (keepReg _ (by decide) (by decide) (by decide) (by decide)).trans ready.wide,
       ready.candidate.transport (fun i hi => keepData _ (by omega) (.inl (by omega))),
       powerWord,ready.zero.transport (fun i _ => keepData _ (by omega) (.inr (by omega)))⟩
  have heapV : BinaryHeap v stop := by
    intro i lo hi
    by_cases included : p.power ≤ i ∧ i < p.power+p.wide
    · obtain ⟨j,bound,rfl⟩ : ∃ j < p.wide, i=p.power+j := ⟨i-p.power,by omega,by omega⟩
      exact powerWord.binary j bound
    rw [keepData i lo (by omega)]
    exact heap i lo hi
  obtain ⟨powered,rPower,values,framed,bin⟩ := repeated_power_run P (pc+49) B stop p a 0 e
    v loopLoc geometry width_eq (by simpa using exponentCap) (by simp [v]) cells (bound_at_end prepareCount) heapV
  have powerPath : BoundedPath P ⟨pc+49,v⟩ ⟨pc+129,powered⟩ (powerTime p e) B := by
    simpa only [show pc+49+80=pc+129 by omega] using rPower
  let z := Function.update powered cmpRemaining ((p.wide:ℕ):ℤ)
  have compInit : BoundedPath P ⟨pc+129,powered⟩ ⟨pc+130,z⟩ 1 B :=
    assign_path setCmp (congrArg some values.wide) (bound_at_end powerPath)
      (by simpa only [Int.natAbs_natCast] using show p.wide≤B by omega)
  have cmpWord : NaturalWord z p.power p.wide (a^e) := by
    rw [←Nat.zero_add e]
    apply values.power.transport
    intro i hi
    exact Function.update_of_ne (by change p.power+i≠150;omega) ..
  have baseAddr : z savedBase = NBase := by
    have unchanged := framed savedBase (by decide) (by change ¬(128=246 ∨ 128=247 ∨ 128=248);decide) (by decide)
      (.inl (by change 128<p.power;omega)) (.inl (by change 128<p.temporary;omega))
    simp only [z,Function.update_of_ne (by decide : savedBase≠cmpRemaining),unchanged]
    exact (keepReg _ (by decide) (by decide) (by decide) (by decide)).trans ready.inputPtr
  have cmpTarget : NaturalWord z NBase p.wide n := by
    apply ready.target.transport
    intro i hi
    have lo : 259≤NBase+i := by omega
    simp only [z,Function.update_of_ne (show NBase+i ≠ cmpRemaining by change NBase+i≠150;omega)]
    exact (framed _ (by omega) (by change ¬(NBase+i=246 ∨ NBase+i=247 ∨ NBase+i=248);omega)
      (by change NBase+i≠255;omega) (.inl (by omega)) (.inl (by omega))).trans
      (keepData _ lo (.inl (by omega)))
  obtain ⟨out,comp,compKeep⟩ := compare_words_run P (pc+130) powerPort savedBase p.power NBase p.wide
    (a^e) n B (pc+36) (pc+141) (pc+137) z cmpLoc powLo inputLo (by omega) (by omega)
    (by decide) (by decide)
    ((Function.update_of_ne (by decide : powerPort≠cmpRemaining) _ _).trans values.powerPtr)
    baseAddr (by simp [z]) cmpWord cmpTarget (bound_at_end compInit)
  have all := boundedPath_trans shape0 (boundedPath_trans one (boundedPath_trans prepareCount
    (boundedPath_trans powerPath (boundedPath_trans compInit comp))))
  refine ⟨out,?_,?_,?_⟩
  · exact boundedPath_mono all (by omega)
  · intro i lo hi
    have r : i≠cmpRemaining := by change i≠150;omega
    rw [compKeep i r (by change i≠151;omega) (by change i≠152;omega)]
    simpa only [z,Function.update_of_ne r] using bin i lo hi
  · intro i lo wc el cc ss cm ca cb pow temp
    exact (compKeep _ cm ca cb).trans <|
      (Function.update_of_ne cm _ _).trans ((framed _ lo wc el pow temp).trans (keepPrep _ el cc ss pow))

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path bound_at_end)
open AKS.IntProgram
open CRT.BitRAM (NaturalWord)
open CRT.SerialIO (clearCursor sourceSize wordControl)

def rootControls : List ℕ :=
  [candidatePort,powerPort,temporaryPort,zeroPort,sizePort,widePort,
   savedBase,savedLength,savedWork,savedOrder,powerExponent]

theorem controlFacts {i : ℕ} (mem : i ∈ rootControls) :
    128 ≤ i ∧ i < 259 ∧ ¬wordControl i ∧ i ≠ exponentLeft ∧ i ≠ clearCursor ∧
      i ≠ sourceSize ∧ i ≠ cmpRemaining ∧ i ≠ cmpA ∧ i ≠ cmpB ∧
      i ≠ trialCursor ∧ i ≠ trialPointer := by
  simp only [rootControls,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [wordControl,candidatePort,powerPort,temporaryPort,zeroPort,sizePort,
      widePort,savedBase,savedLength,savedWork,savedOrder,powerExponent]

private theorem coreFrame_keeps_controls {p : PowerLayout} {m t : Memory} {B : ℕ}
    (frame : coreFrame p m t) (L : p.Valid B) :
    ∀ i ∈ rootControls, t i=m i := by
  intro i mem
  have a := L.powerLo
  have b := L.powerEnd
  obtain ⟨lo,bound,wc,e,cc,ss,rem,ar,br,_,_⟩ := controlFacts mem
  exact frame i lo wc e cc ss rem ar br (.inl (by omega)) (.inl (by omega))

private theorem coreFrame_keeps_cursor {p : PowerLayout} {m t : Memory} {B : ℕ}
    (frame : coreFrame p m t) (L : p.Valid B) :
    t trialCursor=m trialCursor ∧ t trialPointer=m trialPointer := by
  have a := L.powerLo
  have b := L.powerEnd
  constructor
  · apply frame _ (by decide) (by change ¬(134=246 ∨ 134=247 ∨ 134=248);decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (.inl (by change 134 < _;omega))
      (.inl (by change 134 < _;omega))
  · apply frame _ (by decide) (by change ¬(135=246 ∨ 135=247 ∨ 135=248);decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (.inl (by change 135 < _;omega))
      (.inl (by change 135 < _;omega))

private theorem coreFrame_keeps_heap {p : PowerLayout} {m t : Memory}
    (frame : coreFrame p m t) {i : ℕ} (lo : 259 ≤ i)
    (awayPower : i < p.power ∨ p.power+p.wide ≤ i)
    (awayTemp : i < p.temporary ∨ p.temporary+p.wide ≤ i) : t i=m i := by
  apply frame i _ _ _ _ _ _ _ _ awayPower awayTemp
  · omega
  · change ¬ (i=246 ∨ i=247 ∨ i=248); omega
  · change i ≠ 255; omega
  · change i ≠ 203; omega
  · change i ≠ 209; omega
  · change i ≠ 150; omega
  · change i ≠ 151; omega
  · change i ≠ 152; omega

theorem trial_ready_frame {m t : Memory} {p : PowerLayout} {base n a a' e : ℕ}
    (initial : TrialReady m p base n a e)
    (keepCtrl : ∀ i ∈ rootControls, t i=m i)
    (keepZero : ∀ i < p.wide, t (p.zero+i)=m (p.zero+i))
    (keepTarget : ∀ i < p.wide, t (base+i)=m (base+i))
    (candidate : NaturalWord t p.candidate p.size a') :
    TrialReady t p base n a' e := by
  exact ⟨(keepCtrl _ (by decide)).trans initial.candidatePtr,
    (keepCtrl _ (by decide)).trans initial.powerPtr,
    (keepCtrl _ (by decide)).trans initial.temporaryPtr,
    (keepCtrl _ (by decide)).trans initial.zeroPtr,
    (keepCtrl _ (by decide)).trans initial.width,(keepCtrl _ (by decide)).trans initial.wide,
    (keepCtrl _ (by decide)).trans initial.inputPtr,(keepCtrl _ (by decide)).trans initial.exponent,
    candidate,initial.zero.transport keepZero,initial.target.transport keepTarget⟩

private theorem trial_written {m : Memory} {p : PowerLayout} {B stop base n a e j : ℕ}
    (initial : TrialReady m p base n a e)
    (layout : p.Valid B) (inputBound : base+p.wide ≤ p.candidate) (inputLo : 259 ≤ base)
    (j_lt : j < p.size) (aligned : 2^(j+1) ∣ a)
    (heap : BinaryHeap m stop) :
    let t := Function.update (Function.update (Function.update m trialCursor (j:ℤ))
      trialPointer ((p.candidate+j:ℕ):ℤ)) (p.candidate+j) 1
    TrialReady t p base n (a+2^j) e ∧ BinaryHeap t stop ∧
      (∀ i, 128 ≤ i → i ≠ trialCursor → i ≠ trialPointer → i ≠ p.candidate+j → t i=m i) := by
  intro t
  have ⟨aLo,pLo,aEnd,pEnd,tEnd,zEnd⟩ := layout
  have keep (i : ℕ) (c : i ≠ trialCursor) (ptr : i ≠ trialPointer) (a : i ≠ p.candidate+j) :
      t i=m i := by
    simp only [t,Function.update_of_ne c,Function.update_of_ne ptr,Function.update_of_ne a]
  have ctrl (i : ℕ) (mem : i ∈ rootControls) : t i=m i := by
    obtain ⟨_, bound, _, _, _, _, _, _, _, notCursor, notPointer⟩ := controlFacts mem
    exact keep i notCursor notPointer (by omega)
  have keepBank (i : ℕ) (lo : 259 ≤ i) (a : i ≠ p.candidate+j) : t i=m i :=
    keep i (by change i ≠ 134; omega) (by change i ≠ 135;omega) a
  have wt : NaturalWord t p.candidate p.size (a+2^j) := by
    apply (set_trial_bit initial.candidate j_lt aligned).transport
    intro i hi
    by_cases eq : i=j
    · subst i
      simp [t]
    rw [Function.update_of_ne (by omega : p.candidate+i ≠ p.candidate+j)]
    exact keepBank _ (by omega) (by omega)
  refine ⟨trial_ready_frame initial ctrl (fun i _ => keepBank _ (by omega) (by omega))
    (fun i hi => keepBank _ (by omega) (by omega)) wt,?_,fun i _ => keep i⟩
  intro i lo hi
  by_cases eq : i=p.candidate+j
  · right
    simp [eq,t]
  rw [keepBank i lo eq]
  exact heap i lo hi

private theorem root_head_sites {P : Program} {pc : ℕ} (loc : Placed P (pc+36) (rootHead pc)) :
    P.getD (pc+36) .halt = .branch .eq (reg trialCursor) (imm 0) (pc+139) ∧
    P.getD (pc+37) .halt = .arithmetic .add (reg trialCursor) (imm (-1)) (dst trialCursor) ∧
    P.getD (pc+38) .halt = .arithmetic .add (reg candidatePort) (reg trialCursor) (dst trialPointer) ∧
    P.getD (pc+39) .halt = storeBit trialPointer 1 := by
  have z := loc 0 (by change 0 < 4;decide)
  change P.getD (pc+36+0) .halt = .branch .eq (reg trialCursor) (imm 0) (pc+139) at z
  exact ⟨by simpa only [Nat.add_zero] using z,loc 1 (by change 1 < 4;decide),
    loc 2 (by change 2 < 4;decide),loc 3 (by change 3 < 4;decide)⟩

set_option maxHeartbeats 1400000 in
theorem trial_head_run (P : Program) (pc B : ℕ) (p : PowerLayout) (m : Memory) (j : ℕ)
    (loc : Placed P (pc+36) (rootHead pc)) (aReg : m candidatePort=(p.candidate:ℤ))
    (cursor : m trialCursor=((j+1:ℕ):ℤ))
    (cap : p.candidate+j+1 ≤ B) (safe : StoreBound B m) :
    BoundedPath P ⟨pc+36,m⟩
      ⟨pc+40, Function.update (Function.update (Function.update m trialCursor (j:ℤ))
        trialPointer ((p.candidate+j:ℕ):ℤ)) (p.candidate+j) 1⟩ 4 B := by
  have ⟨gate,dec,ptr,write⟩ := root_head_sites loc
  have h : (j:ℤ)+1 ≠ 0 := by omega
  have r : ANTLocal.IntRAM.read m (reg trialCursor) = some ((j:ℤ)+1) := by
    change some (m trialCursor) = _
    rw [cursor]
    norm_cast
  have head : BoundedPath P ⟨pc+36,m⟩ ⟨pc+37,m⟩ 1 B := by
    simpa [comparison,h] using branch_path gate r rfl safe
  let t := Function.update m trialCursor (j:ℤ)
  let t' := Function.update t trialPointer ((p.candidate+j:ℕ):ℤ)
  have q : BoundedPath P ⟨pc+37,m⟩ ⟨pc+38,t⟩ 1 B := by
    apply registerWrite_path dec (x:=((j+1:ℕ):ℤ)) (y:=(-1:ℤ))
    · exact congrArg some cursor
    · rfl
    · simp [arithmetic]
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using show j ≤ B by omega
  have q' : BoundedPath P ⟨pc+38,t⟩ ⟨pc+39,t'⟩ 1 B := by
    apply registerWrite_path ptr (x:=(p.candidate:ℤ)) (y:=(j:ℤ))
    · exact congrArg some ((Function.update_of_ne (by decide : candidatePort ≠ trialCursor) _ _).trans aReg)
    · exact congrArg some (by simp [t])
    · simp [arithmetic]
    · rfl
    · exact bound_at_end q
    · simpa only [Int.natAbs_natCast] using show p.candidate+j ≤ B by omega
  have bit := store_bit write (show t' trialPointer = ((p.candidate+j:ℕ):ℤ) by simp [t'])
    (bound_at_end q') (by simpa using show 1 ≤ B by omega)
  exact boundedPath_trans head (boundedPath_trans q (boundedPath_trans q' bit))

private theorem next_trial_sites {P : Program} {pc : ℕ} (loc : Placed P (pc+137) (nextTrial pc)) :
    P.getD (pc+137) .halt = storeBit trialPointer 0 ∧
      P.getD (pc+138) .halt = jump (pc+36) := by
  have h := loc 0 (by change 0 < 2;decide)
  change P.getD (pc+137+0) .halt = storeBit trialPointer 0 at h
  exact ⟨by simpa only [Nat.add_zero] using h,loc 1 (by change 1 < 2;decide)⟩

def rootTime (p : PowerLayout) (e j : ℕ) : ℕ :=
  1 + j * (22 + 11*p.wide + powerTime p e)

structure RootFrame (m t : Memory) (p : PowerLayout) (base : ℕ) : Prop where
  control : ∀ i ∈ rootControls, t i=m i
  target : ∀ i < p.wide, t (base+i)=m (base+i)
  zeroBank : ∀ i < p.wide, t (p.zero+i)=m (p.zero+i)
  above : ∀ i, p.zero+p.wide ≤ i → 259 ≤ i → t i=m i

theorem RootFrame.refl (m : Memory) (p : PowerLayout) (base : ℕ) : RootFrame m m p base :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem RootFrame.trans {m t z : Memory} {p : PowerLayout} {base : ℕ}
    (first : RootFrame m t p base) (last : RootFrame t z p base) : RootFrame m z p base :=
  ⟨fun i h => (last.control i h).trans (first.control i h),
   fun i h => (last.target i h).trans (first.target i h),
   fun i h => (last.zeroBank i h).trans (first.zeroBank i h),
   fun i h lo => (last.above i h lo).trans (first.above i h lo)⟩

set_option maxHeartbeats 2000000 in
theorem root_search_run (P : Program) (pc n e B stop base : ℕ) (p : PowerLayout)
    (m : Memory) (j a : ℕ) (head : Placed P (pc+36) (rootHead pc))
    (evaluates : Placed P (pc+40) (evaluateTrial pc)) (clears : Placed P (pc+137) (nextTrial pc))
    (geometry : p.Valid B) (inputLo : 259 ≤ base) (inputSep : base+p.wide ≤ p.candidate)
    (width_eq : p.wide=p.size*p.size) (size_pos : 0 < p.size) (kCap : e ≤ p.size)
    (ready : TrialReady m p base n a e) (cursor : m trialCursor=(j:ℤ))
    (jCap : j ≤ p.size) (aligned : 2^j ∣ a) (root_bound : a+2^j ≤ 2^p.size) (root_less : a^e < n)
    (safe : StoreBound B m) (heap : BinaryHeap m stop) :
    ∃ out, BoundedPath P ⟨pc+36,m⟩
        ⟨if searchRoot n e j a then pc+141 else pc+139,out⟩ (rootTime p e j) B ∧
      RootFrame m out p base ∧ BinaryHeap out stop := by
  have ⟨guard,_,_,_⟩ := root_head_sites head
  have ⟨clearOne,rewind⟩ := next_trial_sites clears
  have aLo := geometry.candidateLo
  have aEnd := geometry.candidateEnd
  have pEnd := geometry.powerEnd
  have tEnd := geometry.temporaryEnd
  have zEnd := geometry.zeroEnd
  have wPos : 0 < p.wide := by rw [width_eq]; positivity
  induction j generalizing m a with
  | zero =>
    refine ⟨m,?_,RootFrame.refl m p base,heap⟩
    have go := branch_path guard (show ANTLocal.IntRAM.read m (reg trialCursor) = some 0 from
      congrArg some cursor) rfl safe
    have hne : a^e ≠ n := ne_of_lt root_less
    simpa [searchRoot,hne,rootTime,comparison] using go
  | succ j ih =>
    let t := Function.update (Function.update (Function.update m trialCursor (j:ℤ))
      trialPointer ((p.candidate+j:ℕ):ℤ)) (p.candidate+j) 1
    have start : BoundedPath P ⟨pc+36,m⟩ ⟨pc+40,t⟩ 4 B :=
      trial_head_run P pc B p m j head ready.candidatePtr cursor (by omega) safe
    obtain ⟨tReady,tHeap,tKeep⟩ := trial_written ready geometry inputSep inputLo (by omega) aligned heap
    obtain ⟨out,outPath,hOut,frame⟩ :=
      evaluate_trial_run P pc n (a+2^j) e B stop base p t evaluates geometry
        inputLo inputSep width_eq wPos kCap tReady (bound_at_end start) tHeap
    have started := boundedPath_trans start outPath
    have ctrl (i : ℕ) (hi : i ∈ rootControls) : out i=m i := by
      obtain ⟨lo,bound,_,_,_,_,_,_,_,jc,jp⟩ := controlFacts hi
      exact (coreFrame_keeps_controls frame geometry i hi).trans (tKeep i lo jc jp (by omega))
    have outStable : RootFrame m out p base := by
      refine ⟨ctrl,?_,?_,?_⟩
      · intro i h
        exact (coreFrame_keeps_heap frame (i:=base+i) (by omega) (.inl (by omega)) (.inl (by omega))).trans
          (tKeep _ (by omega) (by change base+i ≠ 134;omega) (by change base+i ≠ 135;omega) (by omega))
      · intro i h
        exact (coreFrame_keeps_heap frame (i:=p.zero+i) (by omega) (.inr (by omega)) (.inr (by omega))).trans
          (tKeep _ (by omega) (by change p.zero+i ≠ 134;omega) (by change p.zero+i ≠ 135;omega) (by omega))
      · intro i level lo
        exact (coreFrame_keeps_heap frame lo (.inr (by omega)) (.inr (by omega))).trans
          (tKeep _ (by omega) (by change i ≠ 134;omega) (by change i ≠ 135;omega) (by omega))
    have aFixed (i : ℕ) (hi : i < p.size) : out (p.candidate+i) = t (p.candidate+i) :=
      coreFrame_keeps_heap frame (i:=p.candidate+i) (by omega) (.inl (by omega)) (.inl (by omega))
    have ⟨cursorKeep,ptrKeep⟩ := coreFrame_keeps_cursor frame geometry
    have cOut : out trialCursor = (j:ℤ) := by
      rw [cursorKeep]
      simp [t,trialCursor,trialPointer,Function.update_of_ne (by omega : 134 ≠ p.candidate+j)]
    have pOut : out trialPointer = ((p.candidate+j:ℕ):ℤ) := by
      rw [ptrKeep]
      simp [t,trialPointer,Function.update_of_ne (by omega : 135 ≠ p.candidate+j)]
    have rootJoin :
        (a+2^j)+(2^j:ℕ) ≤ 2^p.size := by
      rw [pow_succ] at root_bound
      omega
    by_cases equal : (a+2^j)^e=n
    · refine ⟨out,?_,outStable,hOut⟩
      rw [compareNext,equal,if_neg (lt_irrefl _),if_pos rfl] at started
      simp only [searchRoot,equal,if_pos]
      apply boundedPath_mono started
      simp only [rootTime,Nat.succ_mul]
      omega
    by_cases lt : (a+2^j)^e < n
    · rw [compareNext,if_pos lt] at started
      have aWord := tReady.candidate.transport aFixed
      have readyNext := trial_ready_frame ready ctrl outStable.zeroBank outStable.target aWord
      obtain ⟨last,rest,keep,bin⟩ := ih out (a+2^j) readyNext cOut (by omega)
        (aligned_upper aligned) rootJoin lt (bound_at_end started) hOut
      refine ⟨last,?_,outStable.trans keep,bin⟩
      have noGT : ¬ n < (a+2^j)^e := not_lt.mpr lt.le
      rw [searchRoot,if_neg equal,if_neg noGT]
      exact boundedPath_mono (boundedPath_trans started rest) (by simp only [rootTime,Nat.succ_mul];omega)
    have gt : n < (a+2^j)^e := by omega
    rw [compareNext,if_neg lt,if_neg equal] at started
    let u := Function.update out (p.candidate+j) 0
    have cleared := store_bit clearOne pOut (bound_at_end started) (by simp)
    have went := jump_path rewind (bound_at_end cleared)
    have back : BoundedPath P ⟨pc+36,m⟩ ⟨pc+36,u⟩
        (22+11*p.wide+powerTime p e) B :=
      boundedPath_mono (boundedPath_trans started (boundedPath_trans cleared went)) (by omega)
    have trim (i : ℕ) (hi : i ≠ p.candidate+j) : u i=out i :=
      Function.update_of_ne hi _ _
    have kept : RootFrame m u p base := by
      refine ⟨fun i h => (trim i ?_).trans (ctrl i h),
        fun i hi => (trim (base+i) (by omega)).trans (outStable.target i hi),
        fun i hi => (trim (p.zero+i) (by omega)).trans (outStable.zeroBank i hi),
        fun i hi lo => (trim i (by omega)).trans (outStable.above i hi lo)⟩
      have fact := (controlFacts h).2.1
      omega
    have uWord : NaturalWord u p.candidate p.size a := by
      apply (clear_trial_bit ready.candidate (by omega : j < p.size) aligned).transport
      intro i hi
      by_cases eq : i=j
      · subst i
        simp [u]
      have h : p.candidate+i ≠ p.candidate+j := by omega
      rw [trim _ h, Function.update_of_ne h, Function.update_of_ne h, aFixed _ hi]
      exact tKeep _ (by omega) (by change p.candidate+i ≠ 134;omega) (by change p.candidate+i ≠ 135;omega) h
    have uHeap : BinaryHeap u stop := by
      intro i lo hi
      by_cases eq : i=p.candidate+j
      · exact .inl (by simp [u,eq])
      rw [trim i eq]
      exact hOut i lo hi
    obtain ⟨last,rest,keep,bin⟩ := ih u a
      (trial_ready_frame ready kept.control kept.zeroBank kept.target uWord)
      ((trim _ (by change 134 ≠ p.candidate+j;omega)).trans cOut) (by omega) (aligned_lower aligned)
      (by omega) root_less (bound_at_end back) uHeap
    refine ⟨last,?_,kept.trans keep,bin⟩
    rw [searchRoot,if_neg equal,if_pos gt]
    exact boundedPath_mono (boundedPath_trans back rest) (by simp only [rootTime,Nat.succ_mul];omega)

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path bound_at_end inverseWord_range)
open ANT.Ch4.TwoSquaresMachine.Timing (wordValue)
open AKS.IntProgram
open CRT.BitRAM (NaturalWord)
open CRT.SerialIO (clearCursor sourceSize)

private theorem exponent_head_sites {P : Program} {pc : ℕ}
    (loc : Placed P (pc+27) (exponentHead pc)) :
    P.getD (pc+27) .halt=.branch .gt (reg powerExponent) (reg sizePort) (pc+146) ∧
    Placed P (pc+28) (clearCode (pc+28) candidatePort sizePort) ∧
    P.getD (pc+35) .halt=assign (reg sizePort) trialCursor := by
  unfold exponentHead at loc
  obtain ⟨ele,more⟩ := placed_append loc
  have whereEq : pc+27+[Instruction.branch .gt (reg powerExponent) (reg sizePort) (pc+146)].length=pc+28 := by
    simp
  rw [whereEq] at more
  obtain ⟨clearLoc,rest⟩ := placed_append more
  have head := ele 0 (by change 0 < 1;decide)
  change P.getD (pc+27+0) .halt=Instruction.branch .gt (reg powerExponent) (reg sizePort) (pc+146) at head
  have done := rest 0 (by change 0 < 1;decide)
  change _ = assign (reg sizePort) trialCursor at done
  exact ⟨by simpa only [Nat.add_zero] using head,clearLoc,
    by simpa only [clearCode_length,Nat.add_zero,show pc+28+7=pc+35 by omega] using done⟩

private theorem next_exponent_sites {P : Program} {pc : ℕ} (loc : Placed P (pc+139) (nextExponent pc)) :
    P.getD (pc+139) .halt=.arithmetic .add (reg powerExponent) (imm 1) (dst powerExponent) ∧
      P.getD (pc+140) .halt=jump (pc+27) := by
  have x := loc 0 (by change 0 < 2;decide)
  change P.getD (pc+139+0) .halt=Instruction.arithmetic .add (reg powerExponent) (imm 1) (dst powerExponent) at x
  exact ⟨by simpa only [Nat.add_zero] using x,loc 1 (by change 1 < 2;decide)⟩

set_option maxHeartbeats 1300000 in
theorem exponent_head_run (P : Program) (pc B stop base n a e : ℕ) (p : PowerLayout) (m : Memory)
    (loc : Placed P (pc+27) (exponentHead pc)) (geometry : p.Valid B)
    (inputLo : 259 ≤ base) (inputSep : base+p.wide ≤ p.candidate)
    (active : e ≤ p.size) (ready : TrialReady m p base n a e)
    (safe : StoreBound B m) (heap : BinaryHeap m stop) :
    ∃ out, BoundedPath P ⟨pc+27,m⟩ ⟨pc+36,out⟩ (6+4*p.size) B ∧
      out trialCursor=(p.size:ℤ) ∧ TrialReady out p base n 0 e ∧
      RootFrame m out p base ∧ BinaryHeap out stop := by
  have ⟨guard,clearAt,countAt⟩ := exponent_head_sites loc
  have ⟨aLo,pLo,aEnd,pEnd,tEnd,zEnd⟩ := geometry
  have theGuard := branch_path guard (congrArg some ready.exponent) (congrArg some ready.width) safe
  have go : BoundedPath P ⟨pc+27,m⟩ ⟨pc+28,m⟩ 1 B := by
    have eLe : (e:ℤ) ≤ p.size := by exact_mod_cast active
    simpa [comparison,not_lt.mpr eLe] using theGuard
  obtain ⟨z,wiped,empty,frame⟩ := clear_run P (pc+28) candidatePort sizePort
    p.candidate p.size B m clearAt aLo (by omega) (by decide) (by decide)
    ready.candidatePtr ready.width (bound_at_end go)
  have wiped' : BoundedPath P ⟨pc+28,m⟩ ⟨pc+35,z⟩ (4+4*p.size) B :=
    by simpa only [show pc+28+7=pc+35 by omega] using wiped
  let out := Function.update z trialCursor (p.size:ℤ)
  have set : BoundedPath P ⟨pc+35,z⟩ ⟨pc+36,out⟩ 1 B :=
    assign_path countAt (congrArg some ((frame sizePort (by decide) (by decide)
      (.inl (by change 253 < p.candidate;omega))).trans ready.width))
      (bound_at_end wiped') (by simpa only [Int.natAbs_natCast] using show p.size ≤ B by omega)
  have lock : RootFrame m out p base := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨_,bound,_,_,c,s,_,_,_,t,_⟩ := controlFacts hi
      exact (Function.update_of_ne t _ _).trans (frame i c s (.inl (by omega)))
    · intro i hi
      exact (Function.update_of_ne (by change base+i ≠ 134;omega) _ _).trans
        (frame _ (by change base+i ≠ 203;omega) (by change base+i ≠ 209;omega) (.inl (by omega)))
    · intro i hi
      exact (Function.update_of_ne (by change p.zero+i ≠ 134;omega) _ _).trans
        (frame _ (by change p.zero+i ≠ 203;omega) (by change p.zero+i ≠ 209;omega) (.inr (by omega)))
    · intro i above lo
      exact (Function.update_of_ne (by change i ≠ 134;omega) _ _).trans
        (frame i (by change i ≠ 203;omega) (by change i ≠ 209;omega) (.inr (by omega)))
  have digitsZero (i : ℕ) (hi : i < p.size) : out (p.candidate+i)=0 :=
    (Function.update_of_ne (by change p.candidate+i ≠ 134;omega) _ _).trans (empty i hi)
  refine ⟨out,boundedPath_mono (boundedPath_trans go (boundedPath_trans wiped' set)) (by omega),
    by simp [out],trial_ready_frame ready lock.control lock.zeroBank lock.target
      (NaturalWord.zero digitsZero),lock,?_⟩
  intro i lo hi
  by_cases within : p.candidate ≤ i ∧ i < p.candidate+p.size
  · have eq : i=p.candidate+(i-p.candidate) := by omega
    exact .inl (eq ▸ digitsZero _ (by omega))
  have rest := frame i (by change i ≠ 203;omega) (by change i ≠ 209;omega) (by omega)
  rw [show out i = z i from Function.update_of_ne (by change i ≠ 134;omega) _ _,rest]
  exact heap i lo hi

structure ScanFrame (m t : Memory) (p : PowerLayout) (base : ℕ) : Prop where
  control : ∀ i ∈ rootControls, i ≠ powerExponent → t i=m i
  target : ∀ i < p.wide, t (base+i)=m (base+i)
  zeroBank : ∀ i < p.wide, t (p.zero+i)=m (p.zero+i)
  above : ∀ i, p.zero+p.wide ≤ i → 259 ≤ i → t i=m i

theorem ScanFrame.of_root {m t : Memory} {p : PowerLayout} {base : ℕ}
    (f : RootFrame m t p base) : ScanFrame m t p base :=
  ⟨fun i h _ => f.control i h,f.target,f.zeroBank,f.above⟩

theorem ScanFrame.trans {m t u : Memory} {p : PowerLayout} {base : ℕ}
    (h : ScanFrame m t p base) (k : ScanFrame t u p base) : ScanFrame m u p base :=
  ⟨fun i hi nf => (k.control i hi nf).trans (h.control i hi nf),
    fun i hi => (k.target i hi).trans (h.target i hi),
    fun i hi => (k.zeroBank i hi).trans (h.zeroBank i hi),
    fun i hi lo => (k.above i hi lo).trans (h.above i hi lo)⟩

private theorem scanFrame_ready {m t : Memory} {p : PowerLayout} {base n a b e f : ℕ}
    (ready : TrialReady m p base n a e) (frame : ScanFrame m t p base)
    (exp : t powerExponent=(f:ℤ)) (cand : NaturalWord t p.candidate p.size b) :
    TrialReady t p base n b f :=
  ⟨(frame.control _ (by decide) (by decide)).trans ready.candidatePtr,
    (frame.control _ (by decide) (by decide)).trans ready.powerPtr,
    (frame.control _ (by decide) (by decide)).trans ready.temporaryPtr,
    (frame.control _ (by decide) (by decide)).trans ready.zeroPtr,
    (frame.control _ (by decide) (by decide)).trans ready.width,
    (frame.control _ (by decide) (by decide)).trans ready.wide,
    (frame.control _ (by decide) (by decide)).trans ready.inputPtr,exp,
    cand,ready.zero.transport frame.zeroBank,ready.target.transport frame.target⟩

theorem naturalWord_of_heap {m : Memory} {base width stop : ℕ}
    (lo : 259 ≤ base) (hi : base+width ≤ stop) (heap : BinaryHeap m stop) :
    ∃ x, NaturalWord m base width x := by
  let x := (wordValue m base width).toNat
  have ds (i : ℕ) (lt : i < width) := heap (base+i) (by omega) (by omega)
  exact ⟨x,NaturalWord.of_value ds (Int.toNat_of_nonneg (inverseWord_range ds).1).symm⟩

def exponentTime (p : PowerLayout) (fuel : ℕ) : ℕ :=
  1 + fuel * (8+4*p.size+rootTime p p.size p.size)

private theorem rootTime_mono {p : PowerLayout} {a b : ℕ} (h : a ≤ b) (j : ℕ) :
    rootTime p a j ≤ rootTime p b j := by
  unfold rootTime powerTime
  gcongr

set_option maxHeartbeats 2300000 in
theorem exponent_scan_run (P : Program) (pc B stop base n fuel e : ℕ)
    (p : PowerLayout) (m : Memory) (loc : Placed P (pc+27) (exponentHead pc))
    (head : Placed P (pc+36) (rootHead pc)) (evaluate : Placed P (pc+40) (evaluateTrial pc))
    (clear : Placed P (pc+137) (nextTrial pc)) (iterate : Placed P (pc+139) (nextExponent pc))
    (geometry : p.Valid B) (inputLo : 259 ≤ base) (inputSep : base+p.wide ≤ p.candidate)
    (wEq : p.wide=p.size*p.size) (sizePos : 0 < p.size) (stopRoom : p.candidate+p.size ≤ stop)
    (scanLimit : e+fuel = p.size+1) (ePos : 0 < e) (nPos : 0 < n)
    (ready : ∃ a, TrialReady m p base n a e)
    (safe : StoreBound B m) (bin : BinaryHeap m stop) :
    ∃ out, BoundedPath P ⟨pc+27,m⟩
      ⟨if scanPowers n p.size fuel e then pc+141 else pc+146,out⟩
      (exponentTime p fuel) B ∧ ScanFrame m out p base ∧ BinaryHeap out stop := by
  have ⟨guard,_,_⟩ := exponent_head_sites loc
  have ⟨increment,jumpNext⟩ := next_exponent_sites iterate
  have aLo := geometry.candidateLo
  have aEnd := geometry.candidateEnd
  have pEnd := geometry.powerEnd
  have tEnd := geometry.temporaryEnd
  have zEnd := geometry.zeroEnd
  induction fuel generalizing m e with
  | zero =>
    obtain ⟨a,r⟩ := ready
    have beyond : (p.size:ℤ) < e := by exact_mod_cast (show p.size < e by omega)
    have endRun := branch_path guard (congrArg some r.exponent) (congrArg some r.width) safe
    exact ⟨m,by simpa [comparison,beyond,scanPowers,exponentTime] using endRun,
      ScanFrame.of_root (RootFrame.refl m p base),bin⟩
  | succ fuel ih =>
    have candidate : e ≤ p.size := by omega
    obtain ⟨a,r⟩ := ready
    obtain ⟨z,staged,ctr,r0,firstFrame,startBin⟩ :=
      exponent_head_run P pc B stop base n a e p m loc geometry inputLo inputSep candidate r safe bin
    obtain ⟨out,tried,trialFrame,outBin⟩ :=
      root_search_run P pc n e B stop base p z p.size 0 head evaluate clear
        geometry inputLo inputSep wEq sizePos candidate r0 ctr le_rfl (Nat.dvd_zero _)
        (by omega) (by simpa [zero_pow (by omega : e ≠ 0)] using nPos) (bound_at_end staged) startBin
    have all := boundedPath_trans staged tried
    have timeLe := rootTime_mono (p:=p) candidate p.size
    have keep := ScanFrame.of_root (firstFrame.trans trialFrame)
    by_cases found : searchRoot n e p.size 0 = true
    · have atFound : BoundedPath P ⟨pc+27,m⟩ ⟨pc+141,out⟩
          (6+4*p.size+rootTime p e p.size) B := by simpa [found] using all
      refine ⟨out,?_,keep,outBin⟩
      simp only [scanPowers,found,Bool.true_or,if_pos]
      exact boundedPath_mono atFound (by simp only [exponentTime,Nat.succ_mul];omega)
    have notFound : searchRoot n e p.size 0 = false := Bool.eq_false_iff.mpr found
    have atRetry : BoundedPath P ⟨pc+27,m⟩ ⟨pc+139,out⟩
        (6+4*p.size+rootTime p e p.size) B := by simpa [notFound] using all
    let u := Function.update out powerExponent ((e+1:ℕ):ℤ)
    have inc : BoundedPath P ⟨pc+139,out⟩ ⟨pc+140,u⟩ 1 B := by
      apply registerWrite_path increment (x:=(e:ℤ)) (y:=1)
      · exact congrArg some ((trialFrame.control _ (by decide)).trans r0.exponent)
      · rfl
      · simp [arithmetic]
      · rfl
      · exact bound_at_end atRetry
      · simpa only [Int.natAbs_natCast] using show e+1 ≤ B by omega
    have again := jump_path jumpNext (bound_at_end inc)
    have uFrame : ScanFrame out u p base := by
      refine ⟨fun i _ hi => Function.update_of_ne hi _ _,?_,?_,?_⟩
      · intro i _
        exact Function.update_of_ne (by change base+i ≠ 136;omega) _ _
      · intro i _
        exact Function.update_of_ne (by change p.zero+i ≠ 136;omega) _ _
      · intro i _ lo
        exact Function.update_of_ne (by change i ≠ 136;omega) _ _
    have nextFrame := keep.trans uFrame
    have binary : BinaryHeap u stop := by
      intro i lo hi
      have eq : u i=out i := Function.update_of_ne (by change i ≠ 136;omega) _ _
      exact eq ▸ outBin i lo hi
    obtain ⟨b,wb⟩ := naturalWord_of_heap aLo stopRoom binary
    have uExp : u powerExponent=((e+1:ℕ):ℤ) := by simp [u]
    obtain ⟨last,rest,restFrame,hBin⟩ := ih (e+1) u (by omega) (by omega)
      ⟨b,scanFrame_ready r nextFrame uExp wb⟩ (bound_at_end again) binary
    refine ⟨last,?_,nextFrame.trans restFrame,hBin⟩
    simp only [scanPowers,notFound,Bool.false_or]
    exact boundedPath_mono (boundedPath_trans atRetry (boundedPath_trans inc
      (boundedPath_trans again rest))) (by simp only [exponentTime,Nat.succ_mul]; omega)

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (bound_at_end)
open ANT.Ch4.TwoSquaresMachine.Assembly
  (Block blocks seq empty op)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open AKS.IntProgram
open CRT.BitRAM (NaturalWord)
open CRT.BinaryMerge (ControlWrite ControlTrace controlTape controlTape_run)
open CRT.SerialIO (clearCursor sourceSize)

theorem control_emit (ws : List ControlWrite) (pc : ℕ) :
    deterministicCode ((controlTape ws).emit pc)=ws.map ControlWrite.instruction := by
  induction ws generalizing pc with
  | nil => rfl
  | cons c cs ih =>
    change c.instruction :: deterministicCode ((controlTape cs).emit (pc+1)) =
      c.instruction :: cs.map ControlWrite.instruction
    rw [ih]

private theorem trace_placed {ws : List ControlWrite} {P : Program} {pc : ℕ}
    (h : Placed P pc (ws.map ControlWrite.instruction)) : Occurs P pc (controlTape ws) := by
  intro i
  rw [control_emit]
  apply h
  simpa only [CRT.BinaryMerge.controlTape_length,List.length_map] using i.isLt

structure PowerSnapshot (n : ℕ) (m : Memory) : Prop where
  nBase : m savedBase = (inputBase n.size:ℤ)
  size : m savedLength = (n.size:ℤ)
  work : m savedWork = (workBase n.size:ℤ)
  order : m savedOrder = (degreeBound n:ℤ)

theorem PowerSnapshot.frame {n : ℕ} {m out : Memory} {p : PowerLayout} {a : ℕ}
    (s : PowerSnapshot n m) (h : ScanFrame m out p a) : PowerSnapshot n out :=
  ⟨(h.control _ (by decide) (by decide)).trans s.nBase,
   (h.control _ (by decide) (by decide)).trans s.size,
   (h.control _ (by decide) (by decide)).trans s.work,
   (h.control _ (by decide) (by decide)).trans s.order⟩

def setupValues (n : ℕ) : List (ℕ×ℤ) :=
  let L := n.size
  let W := L*L
  let base := inputBase L
  let work := workBase L
  let C := work+W
  [(savedBase,base),(savedLength,L),(savedWork,work),(savedOrder,degreeBound n),(sizePort,L),
   (widePort,W),(candidatePort,C),(powerPort,C+W),(temporaryPort,C+W+W),(zeroPort,C+W+W+W),
   (padStart,base+L),(padLength,((W-L:ℕ):ℤ)),(powerExponent,2)]

def valueWrites (xs : List (ℕ×ℤ)) (m : Memory) : Memory :=
  xs.foldl (fun s r => Function.update s r.1 r.2) m

def setupMemory (n : ℕ) (m : Memory) : Memory := valueWrites (setupValues n) m

theorem valueWrites_frame {xs : List (ℕ×ℤ)} {m : Memory} {i : ℕ}
    (h : i ∉ xs.map Prod.fst) : valueWrites xs m i=m i := by
  induction xs generalizing m with
  | nil => rfl
  | cons a s ih =>
    have ne : i ≠ a.1 := by intro eq; apply h; simp [eq]
    have rest : i ∉ s.map Prod.fst := fun inside => h (by simp [inside])
    exact (ih rest).trans (Function.update_of_ne ne _ _)

theorem setupMemory_heap {n : ℕ} {m : Memory} {i : ℕ} (h : 259 ≤ i) :
    setupMemory n m i=m i := by
  apply valueWrites_frame
  simp only [setupValues,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    savedBase,savedLength,savedWork,savedOrder,sizePort,widePort,candidatePort,powerPort,temporaryPort,
    zeroPort,padStart,padLength,powerExponent]
  omega

set_option maxHeartbeats 1800000 in
theorem setup_trace (n B : ℕ) (m : Memory) (saved : SavedInput n m)
    (Lpos : 0 < n.size) (safe : StoreBound B m)
    (space : workBase n.size+5*(n.size*n.size) ≤ B) :
    ControlTrace B setupWrites m (setupMemory n m) := by
  let L := n.size
  let W := L*L
  let b := inputBase L
  let w := workBase L
  let C := w+W
  have ll : L ≤ W := by
    change L ≤ L*L
    simpa using Nat.mul_le_mul_left L (show 1 ≤ L by exact Lpos)
  have baseGap : w=b+L+64 := rfl
  have room : C+4*W ≤ B := by dsimp [C,w,W,L]; omega
  have bNeg : (degreeBound n : ℤ).natAbs ≤ B := by
    rw [←saved.order]
    exact safe orderBoundReg
  change ControlTrace B [ControlWrite.copy savedBase inputBaseReg, .copy savedLength inputLengthReg,
    .copy savedWork workBaseReg,.copy savedOrder orderBoundReg,.copy sizePort savedLength,
    ⟨widePort,.mul,reg savedLength,reg savedLength⟩,addWrite candidatePort savedWork widePort,
    addWrite powerPort candidatePort widePort, addWrite temporaryPort powerPort widePort,
    addWrite zeroPort temporaryPort widePort,addWrite padStart savedBase savedLength,
    ⟨padLength,.sub,reg widePort,reg savedLength⟩,.literal powerExponent 2] m _
  refine ControlTrace.next (x:=(b:ℤ)) (y:=0) (z:=(b:ℤ))
    (congrArg some saved.base) rfl (by simp [ControlWrite.copy,arithmetic]) ?_ ?_
  · rw [Int.natAbs_natCast]
    dsimp [C] at room
    omega
  refine ControlTrace.next (x:=(L:ℤ)) (y:=0) (z:=(L:ℤ))
    ?_ rfl (by simp [ControlWrite.copy,arithmetic]) (by rw [Int.natAbs_natCast];omega) ?_
  · simpa only [ControlWrite.copy, ANTLocal.IntRAM.read,
       Function.update_of_ne (by decide : inputLengthReg ≠ savedBase)] using congrArg some saved.length
  refine ControlTrace.next (x:=(w:ℤ)) (y:=0) (z:=(w:ℤ))
    ?_ rfl (by simp [ControlWrite.copy,arithmetic]) (by rw [Int.natAbs_natCast];omega) ?_
  · simpa only [ControlWrite.copy,ANTLocal.IntRAM.read,
      Function.update_of_ne (by decide : workBaseReg ≠ savedLength),
      Function.update_of_ne (by decide : workBaseReg ≠ savedBase)] using congrArg some saved.work
  refine ControlTrace.next (x:=(degreeBound n:ℤ)) (y:=0) (z:=(degreeBound n:ℤ))
    ?_ rfl (by simp [ControlWrite.copy,arithmetic]) bNeg ?_
  · simpa only [ControlWrite.copy,ANTLocal.IntRAM.read,
      Function.update_of_ne (by decide : orderBoundReg ≠ savedWork),
      Function.update_of_ne (by decide : orderBoundReg ≠ savedLength),
      Function.update_of_ne (by decide : orderBoundReg ≠ savedBase)] using congrArg some saved.order
  refine ControlTrace.next (x:=(L:ℤ)) (y:=0) (z:=(L:ℤ))
    (by simp [ControlWrite.copy,ANTLocal.IntRAM.read,savedOrder,savedWork,savedLength]) rfl
    (by simp [ControlWrite.copy,arithmetic]) (by rw [Int.natAbs_natCast];omega) ?_
  refine ControlTrace.next (x:=(L:ℤ)) (y:=(L:ℤ)) (z:=(W:ℤ))
    (by simp [ControlWrite.copy,ANTLocal.IntRAM.read,sizePort,savedOrder,savedWork,savedLength,savedBase])
    (by simp [ControlWrite.copy,ANTLocal.IntRAM.read,sizePort,savedOrder,savedWork,savedLength,savedBase])
    (by simp [arithmetic,W]) (by rw [Int.natAbs_natCast];omega) ?_
  refine ControlTrace.next (x:=(w:ℤ)) (y:=(W:ℤ)) (z:=(C:ℤ))
    (by simp [ControlWrite.copy,addWrite,ANTLocal.IntRAM.read,widePort,sizePort,savedOrder,savedWork,
      savedLength,savedBase])
    (by simp [addWrite,ANTLocal.IntRAM.read])
    (by simp [addWrite,arithmetic,C]) (by rw [Int.natAbs_natCast];omega) ?_
  refine ControlTrace.next (x:=(C:ℤ)) (y:=(W:ℤ)) (z:=((C+W:ℕ):ℤ))
    (by simp [addWrite,ANTLocal.IntRAM.read])
    (by simp [addWrite,ANTLocal.IntRAM.read,candidatePort,widePort])
    (by simp [addWrite,arithmetic]) (by rw [Int.natAbs_natCast];omega) ?_
  refine ControlTrace.next (x:=((C+W:ℕ):ℤ)) (y:=(W:ℤ)) (z:=((C+W+W:ℕ):ℤ))
    (by simp [addWrite,ANTLocal.IntRAM.read])
    (by simp [addWrite,ANTLocal.IntRAM.read,powerPort,candidatePort,widePort])
    (by simp [addWrite,arithmetic]) (by rw [Int.natAbs_natCast];omega) ?_
  refine ControlTrace.next (x:=((C+W+W:ℕ):ℤ)) (y:=(W:ℤ)) (z:=((C+W+W+W:ℕ):ℤ))
    (by simp [addWrite,ANTLocal.IntRAM.read])
    (by simp [addWrite,ANTLocal.IntRAM.read,temporaryPort,powerPort,candidatePort,widePort])
    (by simp [addWrite,arithmetic]) (by rw [Int.natAbs_natCast];omega) ?_
  refine ControlTrace.next (x:=(b:ℤ)) (y:=(L:ℤ)) (z:=((b+L:ℕ):ℤ))
    (by simp [ControlWrite.copy,addWrite,ANTLocal.IntRAM.read,zeroPort,temporaryPort,powerPort,candidatePort,
      widePort,sizePort,savedOrder,savedWork,savedLength,savedBase])
    (by simp [ControlWrite.copy,addWrite,ANTLocal.IntRAM.read,zeroPort,temporaryPort,powerPort,candidatePort,
      widePort,sizePort,savedOrder,savedWork,savedLength,savedBase])
    (by simp [addWrite,arithmetic]) (by rw [Int.natAbs_natCast];omega) ?_
  refine ControlTrace.next (x:=(W:ℤ)) (y:=(L:ℤ)) (z:=((W-L:ℕ):ℤ))
    (by simp [ControlWrite.copy,addWrite,ANTLocal.IntRAM.read,padStart,zeroPort,temporaryPort,powerPort,
      candidatePort,widePort])
    (by simp [ControlWrite.copy,addWrite,ANTLocal.IntRAM.read,padStart,zeroPort,temporaryPort,powerPort,
      candidatePort,widePort,sizePort,savedOrder,savedWork,savedLength,savedBase])
    (by simp [arithmetic,Int.natCast_sub ll]) (by rw [Int.natAbs_natCast];omega) ?_
  apply ControlTrace.next (x:=2) (y:=0) (z:=2) rfl rfl (by decide)
  · change 2 ≤ B
    have wb : 259 ≤ b := by dsimp [b,inputBase];omega
    omega
  · exact ControlTrace.empty _

theorem setup_run (P : Program) (pc n B : ℕ) (m : Memory)
    (loc : Placed P pc powerSetup) (saved : SavedInput n m) (Lpos : 0 < n.size)
    (safe : StoreBound B m) (space : workBase n.size+5*(n.size*n.size) ≤ B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+13,setupMemory n m⟩ 13 B := by
  exact controlTape_run P pc B setupWrites m _ (trace_placed loc)
    (setup_trace n B m saved Lpos safe space) safe

end AKS.PowerRAM
end

@[expose] public section
namespace AKS.PowerRAM

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (bound_at_end)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open AKS.IntProgram
open CRT.BitRAM (NaturalWord)
open CRT.BinaryMerge (ControlWrite ControlTrace controlTape controlTape_run)
open CRT.SerialIO (clearCursor sourceSize)

structure PowerStagePlaced (P : Program) (pc reject next : ℕ) : Prop where
  setup : Placed P pc powerSetup
  pad : Placed P (pc+13) (clearCode (pc+13) padStart padLength)
  zero : Placed P (pc+20) (clearCode (pc+20) zeroPort widePort)
  exponents : Placed P (pc+27) (exponentHead pc)
  root : Placed P (pc+36) (rootHead pc)
  eval : Placed P (pc+40) (evaluateTrial pc)
  reset : Placed P (pc+137) (nextTrial pc)
  increment : Placed P (pc+139) (nextExponent pc)
  rejected : Placed P (pc+141) (powerExit reject)
  passed : Placed P (pc+146) (powerExit next)

set_option maxHeartbeats 1500000 in
theorem powerStage_placed {P : Program} {pc reject next : ℕ}
    (h : Placed P pc (powerStageCode pc reject next)) :
    PowerStagePlaced P pc reject next := by
  unfold powerStageCode at h
  obtain ⟨pre,r⟩ := placed_append h
  simp only [setup_length] at r
  obtain ⟨pad,r⟩ := placed_append r
  simp only [clearCode_length,show pc+13+7=pc+20 by omega] at r
  obtain ⟨zero,r⟩ := placed_append r
  simp only [clearCode_length,show pc+20+7=pc+27 by omega] at r
  obtain ⟨exp,r⟩ := placed_append r
  simp only [exponentHead_length,show pc+27+9=pc+36 by omega] at r
  obtain ⟨head,r⟩ := placed_append r
  simp only [show (rootHead pc).length=4 by rfl,show pc+36+4=pc+40 by omega] at r
  obtain ⟨e,r⟩ := placed_append r
  simp only [evaluateTrial_length,show pc+40+97=pc+137 by omega] at r
  obtain ⟨b,r⟩ := placed_append r
  simp only [show (nextTrial pc).length=2 by rfl,show pc+137+2=pc+139 by omega] at r
  obtain ⟨f,r⟩ := placed_append r
  simp only [show (nextExponent pc).length=2 by rfl,show pc+139+2=pc+141 by omega] at r
  obtain ⟨x,y⟩ := placed_append r
  simp only [show (powerExit reject).length=5 by rfl,show pc+141+5=pc+146 by omega] at y
  exact ⟨pre,pad,zero,exp,head,e,b,f,x,y⟩

def restoreValues (n : ℕ) : List (ℕ×ℤ) :=
  [(inputBaseReg,inputBase n.size),(inputLengthReg,n.size),(workBaseReg,workBase n.size),
    (orderBoundReg,degreeBound n)]
def restoreMemory (n : ℕ) (m : Memory) : Memory := valueWrites (restoreValues n) m

private def restoreWrites : List ControlWrite :=
  [.copy inputBaseReg savedBase,.copy inputLengthReg savedLength,
    .copy workBaseReg savedWork,.copy orderBoundReg savedOrder]

set_option maxHeartbeats 1400000 in
theorem power_exit_run (P : Program) (pc target n B : ℕ) (m : Memory)
    (loc : Placed P pc (powerExit target))
    (snapshot : PowerSnapshot n m) (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨target,restoreMemory n m⟩ 5 B ∧
    (restoreMemory n m) inputBaseReg = (inputBase n.size:ℤ) ∧
    (restoreMemory n m) inputLengthReg = (n.size:ℤ) ∧
    (restoreMemory n m) workBaseReg = (workBase n.size:ℤ) ∧
    (restoreMemory n m) orderBoundReg = (degreeBound n:ℤ) ∧
    ∀ i ≥ 259, restoreMemory n m i=m i := by
  have loc' : Placed P pc ((restoreWrites.map ControlWrite.instruction)++[jump target]) := loc
  obtain ⟨part,last⟩ := placed_append loc'
  have imm := fun r => safe r
  have check : ControlTrace B restoreWrites m (restoreMemory n m) := by
    refine .next (x:=(inputBase n.size:ℤ)) (y:=0) (z:=(inputBase n.size:ℤ))
      (congrArg some snapshot.nBase) rfl (by simp [ControlWrite.copy,arithmetic])
      (snapshot.nBase ▸ imm savedBase) ?_
    refine .next (x:=(n.size:ℤ)) (y:=0) (z:=(n.size:ℤ))
      ?_ rfl (by simp [ControlWrite.copy,arithmetic]) (snapshot.size ▸ imm savedLength) ?_
    · simpa only [restoreWrites,ControlWrite.copy,ANTLocal.IntRAM.read,
         Function.update_of_ne (by decide : savedLength ≠ inputBaseReg)] using congrArg some snapshot.size
    refine .next (x:=(workBase n.size:ℤ)) (y:=0) (z:=(workBase n.size:ℤ))
      ?_ rfl (by simp [ControlWrite.copy,arithmetic]) (snapshot.work ▸ imm savedWork) ?_
    · simpa only [restoreWrites,ControlWrite.copy,ANTLocal.IntRAM.read,
        Function.update_of_ne (by decide : savedWork ≠ inputBaseReg),
        Function.update_of_ne (by decide : savedWork ≠ inputLengthReg)] using congrArg some snapshot.work
    refine .next (x:=(degreeBound n:ℤ)) (y:=0) (z:=(degreeBound n:ℤ))
      ?_ rfl (by simp [ControlWrite.copy,arithmetic]) (snapshot.order ▸ imm savedOrder) ?_
    · simpa only [restoreWrites,ControlWrite.copy,ANTLocal.IntRAM.read,
        Function.update_of_ne (by decide : savedOrder ≠ inputBaseReg),
        Function.update_of_ne (by decide : savedOrder ≠ inputLengthReg),
        Function.update_of_ne (by decide : savedOrder ≠ workBaseReg)] using congrArg some snapshot.order
    exact .empty _
  have placed : Occurs P pc (controlTape restoreWrites) := by
    intro i
    rw [control_emit]
    exact part i (by simpa only [CRT.BinaryMerge.controlTape_length,List.length_map] using i.isLt)
  have first : BoundedPath P ⟨pc,m⟩ ⟨pc+4,restoreMemory n m⟩ 4 B :=
    controlTape_run P pc B _ m _ placed check safe
  have j := last 0 (by change 0 < 1;decide)
  change P.getD (pc+4+0) .halt=jump target at j
  have next := jump_path (by simpa only [Nat.add_zero] using j) (bound_at_end first)
  refine ⟨boundedPath_trans first next,?_,?_,?_,?_,?_⟩
  · simp [restoreMemory,valueWrites,restoreValues,inputBaseReg,inputLengthReg,workBaseReg,orderBoundReg]
  · simp [restoreMemory,valueWrites,restoreValues,inputBaseReg,inputLengthReg,workBaseReg,orderBoundReg]
  · simp [restoreMemory,valueWrites,restoreValues,inputBaseReg,inputLengthReg,workBaseReg,orderBoundReg]
  · simp [restoreMemory,valueWrites,restoreValues,orderBoundReg]
  · intro i hi
    apply valueWrites_frame
    simp only [restoreValues,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
      inputBaseReg,inputLengthReg,workBaseReg,orderBoundReg]
    omega

private theorem clear_heap {m out : Memory} {stop a w : ℕ}
    (h : BinaryHeap m stop)
    (zs : ∀ i < w, out (a+i)=0)
    (other : ∀ i, i ≠ clearCursor → i ≠ sourceSize → (i < a ∨ a+w ≤ i) → out i=m i) :
    BinaryHeap out stop := by
  intro i ilo ihi
  by_cases within : a ≤ i ∧ i < a+w
  · left
    have eq : a+(i-a)=i := by omega
    obtain e := zs (i-a) (by omega)
    rwa [eq] at e
  rw [other i (by change i ≠ 203;omega) (by change i ≠ 209;omega) (by omega)]
  exact h i ilo ihi

set_option maxHeartbeats 2300000 in
theorem padded_input_run (P : Program) (pc n B stop : ℕ) (m : Memory)
    (padLoc : Placed P (pc+13) (clearCode (pc+13) padStart padLength))
    (zeroLoc : Placed P (pc+20) (clearCode (pc+20) zeroPort widePort))
    (saved : SavedInput n m) (hn : 1 < n)
    (safe : StoreBound B (setupMemory n m)) (heap : BinaryHeap m stop)
    (space : workBase n.size+5*(n.size*n.size) ≤ B) (stopBig : B ≤ stop) :
    let p := layout n
    ∃ out, BoundedPath P ⟨pc+13,setupMemory n m⟩ ⟨pc+27,out⟩ (8+8*p.wide) B ∧
      (∃ a, TrialReady out p (inputBase n.size) n a 2) ∧ PowerSnapshot n out ∧ BinaryHeap out stop ∧
      (∀ i, p.zero+p.wide ≤ i → 259 ≤ i → out i=m i) := by
  let L := n.size
  let W := L*L
  let A := inputBase L
  let p := layout n
  let s := setupMemory n m
  change ∃ out, BoundedPath P ⟨pc+13,s⟩ ⟨pc+27,out⟩ (8+8*p.wide) B ∧
      (∃ a, TrialReady out p A n a 2) ∧ PowerSnapshot n out ∧ BinaryHeap out stop ∧
      (∀ i, p.zero+p.wide ≤ i → 259 ≤ i → out i=m i)
  have Lpos : 0 < L := Nat.size_pos.mpr (by omega)
  have lw : L ≤ W := by change L ≤ L*L; exact Nat.le_mul_of_pos_right _ Lpos
  have Wpos : 0 < W := by dsimp [W]; positivity
  have aLo : 259 ≤ A := by dsimp [A,inputBase];omega
  have pGeom : p.Valid B := layout_valid n B Lpos space
  have zHi := pGeom.zeroEnd
  have sWp : p.wide=W := rfl
  have sL : p.size=L := rfl
  have zLo := pGeom.powerLo
  have zLo' : 259 ≤ p.zero := by
    have h := pGeom.powerEnd
    have t := pGeom.temporaryEnd
    omega
  have aEnd : A+W ≤ p.candidate := by dsimp [A,p,layout,workBase,W,L];omega
  have close : p.candidate+p.size ≤ B := by
    have b1 := pGeom.candidateEnd
    have b2 := pGeom.powerEnd
    have b3 := pGeom.temporaryEnd
    omega
  have bankI (i : ℕ) (lo : 259 ≤ i) : s i=m i := setupMemory_heap lo
  have sBin : BinaryHeap s stop := fun i lo upper => bankI i lo ▸ heap i lo upper
  have sPad : s padStart=((A+L:ℕ):ℤ) := by rfl
  have sPadW : s padLength=((W-L:ℕ):ℤ) := by rfl
  obtain ⟨t,padRun,tzeros,tFrame⟩ := clear_run P (pc+13) padStart padLength (A+L) (W-L) B
    s padLoc (by omega) (by omega) (by decide) (by decide) sPad sPadW safe
  have padPath : BoundedPath P ⟨pc+13,s⟩ ⟨pc+20,t⟩ (4+4*(W-L)) B :=
    by simpa only [show pc+13+7=pc+20 by omega] using padRun
  have tBin : BinaryHeap t stop := clear_heap sBin tzeros tFrame
  have tZero : t zeroPort=(p.zero:ℤ) := by
    rw [tFrame _ (by decide) (by decide) (.inl (by change 252 < A+L;omega))]
    change ((workBase L+W+W+W+W:ℕ):ℤ) = (((workBase L+W)+3*W:ℕ):ℤ)
    exact_mod_cast (show workBase L+W+W+W+W = (workBase L+W)+3*W by omega)
  have tWide : t widePort=(W:ℤ) := by
    rw [tFrame _ (by decide) (by decide) (.inl (by change 254 < A+L;omega))]
    rfl
  obtain ⟨out,zRun,zeroes,zFrame⟩ := clear_run P (pc+20) zeroPort widePort p.zero W B t
    zeroLoc zLo' (by omega) (by decide) (by decide) tZero tWide (bound_at_end padPath)
  have zRun' : BoundedPath P ⟨pc+20,t⟩ ⟨pc+27,out⟩ (4+4*W) B :=
    by simpa only [show pc+20+7=pc+27 by omega] using zRun
  have outBin : BinaryHeap out stop := clear_heap tBin zeroes zFrame
  have rootLe := pGeom.candidateEnd
  have powLe := pGeom.powerEnd
  have tempLe := pGeom.temporaryEnd
  have registers (i : ℕ) (lo : i < 259) (c : i ≠ clearCursor) (d : i ≠ sourceSize) :
      out i=s i :=
    (zFrame i c d (.inl (by omega))).trans (tFrame i c d (.inl (by omega)))
  have target : NaturalWord out A W n := by
    have dlen := digits_length (n:=n) (by omega)
    apply CRT.SerialIO.decoded_naturalWord (by omega)
    · intro i hi
      have eq : out (A+i) = t (A+i) :=
        zFrame _ (by change A+i ≠ 203;omega) (by change A+i ≠ 209;omega) (.inl (by omega))
      rw [eq,tFrame _ (by change A+i ≠ 203;omega) (by change A+i ≠ 209;omega) (.inl (by omega))]
      rw [bankI _ (by omega)]
      exact saved.word i (by omega)
    · intro i lo hi
      have eq : out (A+i) = t (A+i) :=
        zFrame _ (by change A+i ≠ 203;omega) (by change A+i ≠ 209;omega) (.inl (by omega))
      have a : i-L < W-L := by omega
      have line := tzeros (i-L) a
      rw [show A+L+(i-L)=A+i by omega] at line
      exact eq.trans line
  have ptrPower : out powerPort = (p.power:ℤ) := by
    rw [registers _ (by decide) (by decide) (by decide)]
    rfl
  have ptrTemp : out temporaryPort=(p.temporary:ℤ) := by
    rw [registers _ (by decide) (by decide) (by decide)]
    change ((workBase L+W+W+W:ℕ):ℤ)=(((workBase L+W)+2*W:ℕ):ℤ)
    exact_mod_cast (show workBase L+W+W+W = (workBase L+W)+2*W by omega)
  have ptrZero : out zeroPort=(p.zero:ℤ) :=
    (zFrame _ (by decide) (by decide) (.inl (by change 252 < p.zero;omega))).trans tZero
  obtain ⟨a,wA⟩ := naturalWord_of_heap (base:=p.candidate) (width:=p.size)
    pGeom.candidateLo (by omega) outBin
  refine ⟨out,?_,⟨a,?_⟩,?_,outBin,?_⟩
  · exact boundedPath_mono (boundedPath_trans padPath zRun') (by omega)
  · exact ⟨(registers _ (by decide) (by decide) (by decide)).trans rfl,
      ptrPower,ptrTemp,ptrZero,(registers _ (by decide) (by decide) (by decide)).trans rfl,
      (registers _ (by decide) (by decide) (by decide)).trans rfl,
      (registers _ (by decide) (by decide) (by decide)).trans rfl,
      (registers _ (by decide) (by decide) (by decide)).trans rfl,
      wA,NaturalWord.zero zeroes,target⟩
  · exact ⟨(registers _ (by decide) (by decide) (by decide)).trans rfl,
      (registers _ (by decide) (by decide) (by decide)).trans rfl,
      (registers _ (by decide) (by decide) (by decide)).trans rfl,
      (registers _ (by decide) (by decide) (by decide)).trans rfl⟩
  · intro i hi lo
    exact (zFrame _ (by change i ≠ 203;omega) (by change i ≠ 209;omega) (.inr (by omega))).trans
      ((tFrame _ (by change i ≠ 203;omega) (by change i ≠ 209;omega) (.inr (by omega))).trans (bankI i lo))


def powerStageTime (n : ℕ) : ℕ :=
  26 + 8*(layout n).wide + exponentTime (layout n) (n.size - 1)

theorem powerStageTime_poly (n : ℕ) : powerStageTime n ≤ 200*(n.size+1)^6 := by
  unfold powerStageTime
  have mono : exponentTime (layout n) (n.size-1) ≤ exponentTime (layout n) n.size := by
    unfold exponentTime
    gcongr
    exact Nat.sub_le _ _
  apply le_trans (Nat.add_le_add_left mono _)
  generalize hn : n.size = L
  simp only [layout,exponentTime,rootTime,powerTime,multiplyTime]
  simp only [hn]
  have h3 : 0 ≤ (L:ℤ)^3 := by positivity
  have h4 : 0 ≤ (L:ℤ)^4 := by positivity
  have h5 : 0 ≤ (L:ℤ)^5 := by positivity
  have h6 : 0 ≤ (L:ℤ)^6 := by positivity
  zify
  nlinarith only [sq_nonneg (L:ℤ),Int.natCast_nonneg L,h3,h4,h5,h6]

theorem scanPowers_agrees_test {n : ℕ} (hn : 1<n) :
    scanPowers n n.size (n.size-1) 2 = AKS.perfectPowerTest n := by
  apply Bool.eq_iff_iff.mpr
  exact (scanPowers_perfect_iff hn).trans (AKS.perfectPowerTest_spec n).symm

set_option maxHeartbeats 2700000 in
/-- The complete step-1 instruction sequence, with actual bounded execution:
perfect powers exit at the composite branch and all other inputs proceed to
the order scan. The archive digits and shared input registers survive. -/
theorem power_stage_run (P : Program) (pc reject next n B : ℕ) (m : Memory)
    (placed : Placed P pc (powerStageCode pc reject next))
    (input : SavedInput n m) (hn : 1<n)
    (space : workBase n.size+5*(n.size*n.size) ≤ B)
    (onEntry : StoreBound B m) (heap : HighBits m) :
    ∃ out, BoundedPath P ⟨pc,m⟩
      ⟨if AKS.perfectPowerTest n then reject else next,out⟩ (powerStageTime n) B ∧
      SavedInput n out ∧ HighBits out := by
  obtain ⟨bootAt,padAt,zeroAt,exAt,rootAt,evalAt,resetAt,incAt,rejAt,nextAt⟩ :=
    powerStage_placed placed
  let L := n.size
  let p := layout n
  let A := inputBase L
  have sizePos : 0<L := Nat.size_pos.mpr (by omega)
  have geom : p.Valid B := layout_valid n B sizePos space
  have widths : p.wide=p.size*p.size := rfl
  have aLo : 259≤A := by dsimp [A,inputBase];omega
  have sep : A+p.wide≤p.candidate := by dsimp [A,p,L,layout,workBase];omega
  have mBin : BinaryHeap m (B+1) := fun i hi _ => by obtain qq := heap i hi; omega
  have setup := setup_run P pc n B m bootAt input sizePos onEntry space
  have sBound := bound_at_end setup
  obtain ⟨prepared,preparing,ready,snapshot,pBin,high0⟩ :=
    padded_input_run P pc n B (B+1) m padAt zeroAt input hn sBound mBin space (by omega)
  have stopRoom : p.candidate+p.size≤B+1 := by
    have ⟨_,_,b,c,d,e⟩ := geom
    omega
  obtain ⟨s,scanned,keep,sBin⟩ := exponent_scan_run P pc B (B+1) A n (L-1) 2 p prepared
    exAt rootAt evalAt resetAt incAt geom aLo sep widths sizePos stopRoom
    (by change 2+(L-1)=L+1;omega) (by decide) (by omega) ready (bound_at_end preparing) pBin
  have ss := snapshot.frame keep
  have safeScanned := bound_at_end scanned
  have complete : BoundedPath P ⟨if AKS.perfectPowerTest n then pc+141 else pc+146,s⟩
      ⟨if AKS.perfectPowerTest n then reject else next,restoreMemory n s⟩ 5 B ∧
      (restoreMemory n s) inputBaseReg=(inputBase L:ℤ) ∧
      (restoreMemory n s) inputLengthReg=(L:ℤ) ∧
      (restoreMemory n s) workBaseReg=(workBase L:ℤ) ∧
      (restoreMemory n s) orderBoundReg=(degreeBound n:ℤ) ∧
      ∀ i ≥ 259, restoreMemory n s i=s i := by
    cases eq : AKS.perfectPowerTest n with
    | false => simpa using
        power_exit_run P (pc+146) next n B s nextAt ss (bound_at_end scanned)
    | true => simpa using
        power_exit_run P (pc+141) reject n B s rejAt ss (bound_at_end scanned)
  obtain ⟨returned,outBase,outSize,outWork,outOrder,high1⟩ := complete
  have scanned' : BoundedPath P ⟨pc+27,prepared⟩
      ⟨if AKS.perfectPowerTest n then pc+141 else pc+146,s⟩ (exponentTime p (L-1)) B := by
    change BoundedPath P ⟨pc+27,prepared⟩
      ⟨if scanPowers n n.size (n.size-1) 2 then pc+141 else pc+146,s⟩ (exponentTime p (L-1)) B at scanned
    rw [scanPowers_agrees_test hn] at scanned
    exact scanned
  refine ⟨_,?_,⟨outBase,outSize,outWork,outOrder,?_⟩,?_⟩
  · have done := boundedPath_trans setup (boundedPath_trans preparing (boundedPath_trans scanned' returned))
    have tickBound : 13 + (8+8*p.wide + (exponentTime p (L-1) + 5)) ≤ powerStageTime n := by
      change 13 + (8+8*p.wide + (exponentTime p (L-1)+5)) ≤ 26+8*p.wide+exponentTime p (L-1)
      omega
    exact boundedPath_mono done tickBound
  · intro i hi
    have aW : i<p.wide := by
      have mul : L ≤ L*L := Nat.le_mul_of_pos_right _ sizePos
      dsimp [p,layout,L] at *
      omega
    obtain ⟨_, r⟩ := ready
    rw [high1 _ (by change 259 ≤ A+i;omega),keep.target i aW,r.target.digits i aW,
        ANT.Ch4.AdaptiveDivision.binaryDigits_at]
    rfl
  · intro i hi
    rw [high1 i hi]
    by_cases small : i<B+1
    · rcases sBin i hi small with binary|binary <;> simp [binary]
    have zEnd := geom.zeroEnd
    have far : p.zero+p.wide ≤ i := by omega
    rw [keep.above i far hi,high0 i far hi]
    exact heap i hi

end AKS.PowerRAM
end
