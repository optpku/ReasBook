/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_2_2
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn

/-! # Theorem 4 3 1: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def inverseMod (n b : ℕ) : ℤ := Euclid.t n b (Euclid.divisions n b) % (n : ℤ)

theorem inverseMod_spec (n b : ℕ) (hn : 0 < n) (hb : b < n) (hcop : Nat.Coprime b n) :
    0 ≤ inverseMod n b ∧ inverseMod n b < n ∧ Int.ModEq n ((b : ℤ) * inverseMod n b) 1 := by
      have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      have h := Euclid.trace_bezout n b hb.le (Euclid.divisions n b) (Nat.le_succ _)
      have hr : Euclid.r n b (Euclid.divisions n b) = 1 := by
        change (Euclid.result n b).r = 1
        rw [Euclid.result_gcd n b hb.le, Nat.gcd_comm]
        exact hcop
      rw [hr, Nat.cast_one] at h
      have hi : (b : ℤ) * Euclid.t n b (Euclid.divisions n b) ≡ 1 [ZMOD n] := by
        apply Int.modEq_iff_dvd.mpr
        exact ⟨Euclid.s n b (Euclid.divisions n b), by linarith⟩
      unfold inverseMod
      exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn',
        ((Int.mod_modEq _ _).mul_left (b : ℤ)).trans hi⟩

end ANT.Ch4
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open TwoSquaresMachine.Timing

/-- The scanned quotient prefix is the corresponding right shift of the quotient. -/
theorem quotientPrefix (x d j : ℕ) :
    (x / 2^j) / d = (x / d) / 2^j := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm (2^j)]

/-- The restoring subtraction produces the next bit of the quotient and
preserves the quotient and remainder decomposition of the scanned prefix. -/
theorem restorePrefix_quotient (x d j : ℕ) (positive : 0 < d) :
    let p := x / 2^(j+1)
    let digit := (x / 2^j) % 2
    let incoming := 2*(p%d)+digit
    let flag := if incoming < d then 0 else 1
    let r := if incoming < d then incoming else incoming-d
    (x / 2^j) / d = 2*(p/d)+flag ∧
    (x / 2^j) % d = r ∧
    flag = (x/d/2^j)%2 := by
  dsimp only
  let p := x / 2^(j+1)
  let digit := (x / 2^j) % 2
  let incoming := 2*(p%d)+digit
  have hprefix : p = (p/d)*d+p%d := by
    rw [Nat.mul_comm (p/d), Nat.add_comm]
    exact (Nat.mod_add_div p d).symm
  have hremain := Nat.mod_lt p positive
  have hbit : digit < 2 := Nat.mod_lt _ (by decide)
  have translated : x / 2^j = 2*(p/d)*d + incoming := by
    calc x / 2^j = 2*p+digit := nextPrefix x j
         _ = 2*((p/d)*d+p%d)+digit := congrArg (fun n : ℕ => 2*n+digit) hprefix
         _ = 2*(p/d)*d+incoming := by dsimp [incoming]; ring
  have obtainQR {q r : ℕ} (decompose : x / 2^j = q*d+r) (reduced : r < d) :
      (x / 2^j) / d = q ∧ (x / 2^j) % d = r := by
    rw [decompose, Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt reduced, Nat.mod_eq_of_lt reduced]
    exact ⟨Nat.zero_add _, rfl⟩
  change _ = 2*(p/d)+(if incoming < d then 0 else 1) ∧
    _ = (if incoming < d then incoming else incoming-d) ∧ _
  by_cases small : incoming < d
  · obtain ⟨quo, rem⟩ := obtainQR translated small
    refine ⟨by simpa only [if_pos small,Nat.add_zero] using quo,
      by simpa only [if_pos small] using rem,?_⟩
    rw [← quotientPrefix, quo]
    change (if incoming < d then 0 else 1) = (2*(p/d))%2
    rw [if_pos small]
    omega
  · have le : d ≤ incoming := Nat.le_of_not_gt small
    have reduced : incoming-d < d := by dsimp [incoming]; omega
    have eq : x / 2^j = (2*(p/d)+1)*d+(incoming-d) := by
      rw [translated,Nat.add_mul,Nat.one_mul]
      omega
    obtain ⟨quo,rem⟩ := obtainQR eq reduced
    refine ⟨by simpa only [if_neg small] using quo,by simpa only [if_neg small] using rem,?_⟩
    rw [← quotientPrefix,quo]
    change (if incoming < d then 0 else 1) = (2*(p/d)+1)%2
    rw [if_neg small]
    omega

/-- The same bit equality in the signed type used by the physical register. -/
theorem restorePrefix_outerBit (x d j : ℕ) (positive : 0 < d) :
    (if (2 : ℤ) * (↑((x / 2^(j+1))%d) : ℤ) + (↑((x / 2^j)%2) : ℤ) < (d : ℤ)
      then (0 : ℤ) else 1) = (↑((x/d/2^j)%2) : ℤ) := by
  obtain ⟨_,_,h⟩ := restorePrefix_quotient x d j positive
  let incoming := 2*((x / 2^(j+1))%d)+(x / 2^j)%2
  have expanded : (↑incoming : ℤ) =
      (2 : ℤ) * (↑((x / 2^(j+1))%d) : ℤ) + (↑((x / 2^j)%2) : ℤ) := by
    simp [incoming,Nat.cast_add,Nat.cast_mul]
  rw [← expanded]
  change (if (incoming : ℤ) < (d : ℤ) then (0 : ℤ) else 1) = (↑((x/d/2^j)%2) : ℤ)
  change (if incoming < d then 0 else 1) = (x/d/2^j)%2 at h
  by_cases small : incoming < d
  · have sInt : (incoming : ℤ) < (d : ℤ) := by exact_mod_cast small
    rw [if_pos sInt, ← h, if_pos small]
    rfl
  · have sInt : ¬(incoming : ℤ) < (d : ℤ) := by exact_mod_cast small
    rw [if_neg sInt, ← h, if_neg small]
    rfl

/-- A reduced high numerator seed gives a zero quotient prefix and bounds
the width needed to record the quotient. -/
theorem reducedSeed_quotient_fits {x d t : ℕ} (seed : x / 2^t < d) :
    x / d / 2^t = 0 ∧ x/d < 2^t := by
  have skipped : x / d / 2^t = 0 := by
    rw [← quotientPrefix,Nat.div_eq_of_lt seed]
  refine ⟨skipped,?_⟩
  by_contra! h
  have nonzero := (Nat.le_div_iff_mul_le (show 0 < 2^t by positivity)).2
    (show 1*2^t ≤ x/d by simpa using h)
  omega

/-- Decode a quotient bank after every active location has been written. -/
theorem recordedQuotient_value (m : Memory) (qBase x d t : ℕ)
    (seed : x / 2^t < d)
    (recorded : ∀ i < t, m (qBase+i) = (↑((x/d/2^i)%2) : ℤ)) :
    wordValue m qBase t = (↑(x/d) : ℤ) := by
  rw [highPrefix_value m (x/d) qBase 0 t (by
    intro i hi
    simpa only [Nat.zero_add] using recorded i hi)]
  simp only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt (reducedSeed_quotient_fits seed).2]

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

/-- The restoring-column setup with the continuation address chosen by the caller. -/
def scanPrefixWithExit (pc exit : ℕ) : Program :=
  .branch .eq (.direct scanCursor) (.constant 0) exit :: (scanPrefix pc).tail

private theorem quotientScanValueCongr {m n : Memory} {a w : ℕ}
    (h : ∀ i < w, n (a + i) = m (a + i)) : wordValue n a w = wordValue m a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
      rw [wordValue, wordValue, h w (by omega), ih (fun i hi => h i (by omega))]

set_option maxHeartbeats 900000 in
/-- Execute the active column and expose its quotient bit at the physical
fallthrough before the caller stores the bit or starts the next column. -/
theorem scanColumn_quotient_run (P : Program) (pc exit a b u w t x d j : ℕ) (m : Memory)
    (fetch : ∀ k < 5, P.getD (pc+k) .halt = (scanPrefixWithExit pc exit).getD k .halt)
    (column : Occurs P (pc+5) (columnBlock scanRemainder scanDivisor scanWidth scanDigit outerBit))
    (banks : ScanBanks a b u w t)
    (ready : ScanReady m a b u w t x d (j + 1)) (remaining : j < t)
    (positive : 0 < d) (fits : 2 * (d : ℤ) ≤ 2 ^ w) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc+49,out⟩ (19 + 32 * w) ∧
      ScanReady out a b u w t x d j ∧ ScanFrame m out a w ∧
      out outerBit = (↑((x/d/2^j)%2) : ℤ) := by
  let bit := (((x / 2 ^ j) % 2 : ℕ) : ℤ)
  let m1 := Function.update m scanCursor (j : ℤ)
  let m2 := Function.update m1 ptr ((u + j : ℕ) : ℤ)
  let m3 := Function.update m2 scanDigit bit
  let m4 := Function.update m3 span (w : ℤ)
  have f0 : P.getD pc .halt = .branch .eq (.direct scanCursor) (.constant 0) (exit) := by
    have first := fetch 0 (by decide)
    rw [Nat.add_zero] at first
    exact first
  have f1 : P.getD (pc + 1) .halt =
      .arithmetic .sub (.direct scanCursor) (.constant 1) (.direct scanCursor) := fetch 1 (by decide)
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct scanNumerator) (.direct scanCursor) (.direct ptr) := fetch 2 (by decide)
  have f3 : P.getD (pc + 3) .halt =
      .arithmetic .add (.indirect ptr) (.constant 0) (.direct scanDigit) := fetch 3 (by decide)
  have f4 : P.getD (pc + 4) .halt =
      .arithmetic .add (.direct scanWidth) (.constant 0) (.direct span) := fetch 4 (by decide)
  have enter : Path P ⟨pc,m⟩ ⟨pc + 1,m⟩ 1 := by
    apply path1
    rw [step, f0]
    simp [ANTLocal.IntRAM.read, comparison, ready.left]
    omega
  have decrement : Path P ⟨pc + 1,m⟩ ⟨pc + 2,m1⟩ 1 := by
    apply path1
    rw [step, f1]
    simp [ANTLocal.IntRAM.read, address, arithmetic, ready.left, m1]
  have pointer : Path P ⟨pc + 2,m1⟩ ⟨pc + 3,m2⟩ 1 := by
    apply path1
    rw [step, f2]
    simp [ANTLocal.IntRAM.read, address, arithmetic, ready.numPtr, m1, m2, scanCursor, scanNumerator]
  have incoming : m2 (u + j) = bit := by
    have many : 64 ≤ u + j := by have h := banks.numerator; omega
    simpa [m2, m1, Function.update_of_ne (show u + j ≠ ptr by change u + j ≠ 19; omega),
      Function.update_of_ne (show u + j ≠ scanCursor by change u + j ≠ 37; omega), bit]
      using ready.numerals j remaining
  have readActual : ANTLocal.IntRAM.read m2 (.indirect ptr) = some bit := by
    have base : m2 ptr = ((u + j : ℕ) : ℤ) := by simp [m2]
    have index : ((u + j : ℕ) : ℤ).toNat = u + j := by omega
    rw [ANTLocal.IntRAM.read, base, if_pos (Int.natCast_nonneg _), index, incoming]
  have bitLoad : Path P ⟨pc + 3,m2⟩ ⟨pc + 4,m3⟩ 1 := by
    apply path1
    rw [step, f3]
    simp only [readActual]
    simp [ANTLocal.IntRAM.read, address, arithmetic, m3]
  have reload : Path P ⟨pc + 4,m3⟩ ⟨pc + 5,m4⟩ 1 := by
    apply path1
    rw [step, f4]
    simp [ANTLocal.IntRAM.read, address, arithmetic, m4, m3, m2, m1, ready.activeWidth,
      scanWidth, scanDigit, scanCursor, ptr]
  have controls (k : ℕ) (hk : 32 ≤ k) (hd : k ≠ scanDigit) (hc : k ≠ scanCursor) : m4 k = m k := by
    simp [m4, m3, m2, m1, Function.update_of_ne hd, Function.update_of_ne hc,
      Function.update_of_ne (show k ≠ span by change k ≠ 5; omega),
      Function.update_of_ne (show k ≠ ptr by change k ≠ 19; omega)]
  have digit : m4 scanDigit = bit := by simp [m4,m3,span,scanDigit]
  have cursor : m4 scanCursor = (j : ℤ) := by
    simp [m4,m3,m2,m1,span,scanDigit,scanCursor,ptr]
  have bitOk : bit = 0 ∨ bit = 1 := by
    have h : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hh : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
    rcases hh with z|o
    · exact .inl (congrArg (fun n : ℕ => (n : ℤ)) z)
    · exact .inr (congrArg (fun n : ℕ => (n : ℤ)) o)
  have wordA (i : ℕ) (_ : i < w) : m4 (a + i) = m (a + i) := by
    have h := banks.remainder
    apply controls <;> try omega
    · change a + i ≠ 36; omega
    · change a + i ≠ 37; omega
  have wordB (i : ℕ) (_ : i < w) : m4 (b + i) = m (b + i) := by
    have h := banks.divisor
    apply controls <;> try omega
    · change b + i ≠ 36; omega
    · change b + i ≠ 37; omega
  have va : wordValue m4 a w = (((x / 2 ^ (j + 1)) % d : ℕ) : ℤ) :=
    (quotientScanValueCongr wordA).trans ready.remValue
  have vb : wordValue m4 b w = (d : ℤ) := (quotientScanValueCongr wordB).trans ready.divValue
  have ha := banks.remainder
  have hb := banks.divisor
  obtain ⟨out, ran, flag, value, _, digits, frame⟩ := column_run P (pc + 5)
    scanRemainder scanDivisor scanWidth scanDigit outerBit a b w m4 bit column
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change 32 < a; omega) (by change 33 < a; omega) ha (by omega) banks.apartDiv
    (.inl (by change 35 < a; omega)) (.inl (by change 36 < a; omega))
    ((controls _ (by decide) (by decide) (by decide)).trans ready.remPtr)
    ((controls _ (by decide) (by decide) (by decide)).trans ready.divPtr)
    (by simp [m4]) ((controls _ (by decide) (by decide) (by decide)).trans ready.activeWidth)
    digit bitOk (fun i hi => by rw [wordA i hi]; exact ready.remBinary i hi)
    (fun i hi => by rw [wordB i hi]; exact ready.divBinary i hi)
    (by rw [vb]; exact_mod_cast positive)
    (by rw [va, vb]; exact_mod_cast Nat.mod_lt (x / 2 ^ (j + 1)) positive)
    (by rw [vb]; exact fits)
  have path : Path P ⟨pc,m⟩ ⟨pc+49,out⟩ (19 + 32*w) :=
    bound_mono (path_trans (path_trans (path_trans (path_trans (path_trans enter
      decrement) pointer) bitLoad) reload) ran) (by omega)
  have quotientBit : out outerBit = (↑((x/d/2^j)%2) : ℤ) := by
    rw [va,vb] at flag
    exact flag.trans (restorePrefix_outerBit x d j positive)
  have stable : ScanFrame m out a w := fun k hk hd hc ho =>
    (frame k hk ho).trans (controls k hk hd hc)
  have immDiv (i : ℕ) (hi : i < w) : out (b + i) = m (b + i) := by
    apply stable _ (by omega) (by change b + i ≠ 36; omega) (by change b + i ≠ 37; omega)
    rcases banks.apartDiv with left | right
    · exact .inr (by omega)
    · exact .inl (by omega)
  have ur := banks.numerator
  have nums (i : ℕ) (hi : i < t) : out (u + i) = m (u + i) := by
    apply stable _ (by omega) (by change u + i ≠ 36; omega) (by change u + i ≠ 37; omega)
    rcases banks.apartNum with left | right
    · exact .inr (by omega)
    · exact .inl (by omega)
  have keepCursor : out scanCursor = (j : ℤ) :=
    (frame _ (by decide) (.inl (by change 37 < a; omega))).trans cursor
  have residue : wordValue out a w = (((x / 2 ^ j) % d : ℕ) : ℤ) := by
    rw [va,vb] at value
    simpa only [bit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      value.trans (next_prefix_remainder x d j positive)
  exact ⟨out,path,⟨
    (stable _ (by decide) (by decide) (by decide) (.inl (by change 32 < a; omega))).trans ready.remPtr,
    (stable _ (by decide) (by decide) (by decide) (.inl (by change 33 < a; omega))).trans ready.divPtr,
    (stable _ (by decide) (by decide) (by decide) (.inl (by change 34 < a; omega))).trans ready.numPtr,
    (stable _ (by decide) (by decide) (by decide) (.inl (by change 35 < a; omega))).trans ready.activeWidth,
    keepCursor,digits,(fun i hi => by rw [immDiv i hi]; exact ready.divBinary i hi),residue,
    (quotientScanValueCongr immDiv).trans ready.divValue,
    (fun i hi => (nums i hi).trans (ready.numerals i hi))⟩,stable,quotientBit⟩

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section

namespace ANT.Ch4.InverseMachine
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety

abbrev quotientBaseReg := 73
abbrev quotientCountReg := 74
abbrev quotientWritePtr := 76

/-- Preserve the checked restoring instructions and redirect only the
unconditional column rewind to the quotient-digit store. -/
def recordingCode (base : ℕ) : Program :=
  ((List.range 80).map fun i =>
    if i=62 then .branch .eq (.constant 0) (.constant 0) (base+81)
    else shiftInstruction base (roundTape.getD i .halt)) ++
  [.branch .eq (.constant 0) (.constant 0) (base+84),
   .arithmetic .add (.direct quotientBaseReg) (.direct scanCursor) (.direct quotientWritePtr),
   .arithmetic .add (.direct outerBit) (.constant 0) (.indirect quotientWritePtr),
   .branch .eq (.constant 0) (.constant 0) (base+13)]

def recordingBlock : Block :=
  ⟨84, fun base => (recordingCode base).map Instr.deterministic⟩

theorem recording_contents {P : Program} {base : ℕ}
    (loc : Occurs P base recordingBlock) (i : ℕ) (hi : i < 80) (plain : i ≠ 62) :
    P.getD (base+i) .halt = shiftInstruction base (roundTape.getD i .halt) := by
  have atIndex := loc ⟨i,by change i<84;omega⟩
  change P.getD (base+i) .halt =
    (deterministicCode (recordingBlock.emit base)).getD i .halt at atIndex
  have e : deterministicCode (recordingBlock.emit base)=recordingCode base := by
    simp [recordingBlock,deterministicCode,List.map_map,Function.comp_def]
  rw [e,recordingCode] at atIndex
  let front : Program := (List.range 80).map fun i =>
    if i=62 then .branch .eq (.constant 0) (.constant 0) (base+81)
    else shiftInstruction base (roundTape.getD i .halt)
  change P.getD (base+i) .halt = (front ++ _).getD i .halt at atIndex
  have small : i < front.length := by simpa [front] using hi
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left small] at atIndex
  simpa [front,List.getD_eq_getElem?_getD,List.getElem?_range,hi,plain] using atIndex

private theorem jumpTo {P : Program} {pc dst B : ℕ} {m : Memory}
    (code : P.getD pc .halt=.branch .eq (.constant 0) (.constant 0) dst)
    (safe : StoreBound B m) : BoundedPath P ⟨pc,m⟩ ⟨dst,m⟩ 1 B :=
  unchangedStep (by
    change step P ⟨pc,m⟩ = some ⟨dst,m⟩
    unfold step
    rw [code]
    rfl) safe

theorem boundedPath_final {P : Program} {s t : State} {ticks B : ℕ}
    (cert : BoundedPath P s t ticks B) : StoreBound B t.memory := by
  obtain ⟨fuel,_,h,bound⟩ := cert
  exact bound fuel le_rfl t h

theorem registerWrite_path {P : Program} {pc i : ℕ} {m : Memory}
    {op : Arithmetic} {left right : Operand} {dest : Destination} {x y z : ℤ} {B : ℕ}
    (fetch : P.getD pc .halt=.arithmetic op left right dest)
    (l : ANTLocal.IntRAM.read m left=some x) (r : ANTLocal.IntRAM.read m right=some y)
    (v : arithmetic op x y=some z) (addr : address m dest=some i)
    (safe : StoreBound B m) (val : z.natAbs ≤ B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m i z⟩ 1 B := by
  have execution : step P ⟨pc,m⟩ = some ⟨pc+1,Function.update m i z⟩ := by
    unfold step
    rw [fetch]
    simp [l,r,v,addr,Option.bind]
  refine ⟨1,le_rfl,execution,?_⟩
  intro elapsed be h hh
  have short : elapsed=0 ∨ elapsed=1 := by omega
  rcases short with rfl|rfl
  · change some ⟨pc,m⟩ = some h at hh
    cases hh
    exact safe
  · change step P ⟨pc,m⟩ = some h at hh
    rw [execution] at hh
    cases hh
    exact boundedUpdate safe val

def recordedDigit (m : Memory) (q j : ℕ) (bit : ℤ) : Memory :=
  Function.update (Function.update m quotientWritePtr ((q+j:ℕ):ℤ)) (q+j) bit

set_option maxHeartbeats 1500000 in
theorem recording_store (P : Program) (base q j B stop L : ℕ)
    (m : Memory) (bit : ℤ) (loc : Occurs P base recordingBlock)
    (qreg : m quotientBaseReg = q) (cursor : m scanCursor = j)
    (bitCell : m outerBit = bit) (bitRange : 0 ≤ bit ∧ bit ≤ 1)
    (indexLo : 259 ≤ q+j) (indexStop : q+j < stop) (indexCap : q+j ≤ B)
    (good : RoundGood L stop B 62 m) :
    BoundedPath P ⟨base+62,m⟩ ⟨base+13,recordedDigit m q j bit⟩ 4 B ∧
      RoundGood L stop B 13 (recordedDigit m q j bit) := by
  let mid := Function.update m quotientWritePtr ((q+j:ℕ):ℤ)
  let out := recordedDigit m q j bit
  have f62 : P.getD (base+62) .halt = .branch .eq (.constant 0) (.constant 0) (base+81) :=
    loc ⟨62,by decide⟩
  have f81 : P.getD (base+81) .halt =
      .arithmetic .add (.direct quotientBaseReg) (.direct scanCursor) (.direct quotientWritePtr) :=
    loc ⟨81,by decide⟩
  have f82 : P.getD (base+82) .halt =
      .arithmetic .add (.direct outerBit) (.constant 0) (.indirect quotientWritePtr) :=
    loc ⟨82,by decide⟩
  have f83 : P.getD (base+83) .halt = .branch .eq (.constant 0) (.constant 0) (base+13) :=
    loc ⟨83,by decide⟩
  have step62 := jumpTo f62 good.bound
  have step81 : BoundedPath P ⟨base+81,m⟩ ⟨base+82,mid⟩ 1 B := by
    apply registerWrite_path f81 (m:=m) (z:=((q+j:ℕ):ℤ)) (x:=q) (y:=j)
    · exact congrArg some qreg
    · exact congrArg some cursor
    · simp [arithmetic,Int.natCast_add]
    · rfl
    · exact good.bound
    · simpa only [Int.natAbs_natCast] using indexCap
  have step82 : BoundedPath P ⟨base+82,mid⟩ ⟨base+83,out⟩ 1 B := by
    apply registerWrite_path f82 (m:=mid) (z:=bit) (i:=q+j) (x:=bit) (y:=0)
    · simpa [ANTLocal.IntRAM.read,mid,outerBit,quotientWritePtr] using bitCell
    · rfl
    · simp [arithmetic]
    · rw [address, show mid quotientWritePtr = ((q+j:ℕ):ℤ) by simp only [mid,Function.update_self]]
      simp only [Int.natCast_nonneg,if_true,Int.toNat_natCast]
    · exact boundedPath_final step81
    · have one : 1 ≤ B := by omega
      omega
  have safe := boundedPath_final step82
  have step83 := jumpTo f83 safe
  refine ⟨boundedPath_trans step62 (boundedPath_trans step81 (boundedPath_trans step82 step83)),?_⟩
  apply roundGood_rewind
  apply roundGood_frame good ?_ ?_ safe
  · intro cell lo
    simp only [out,recordedDigit,Function.update_of_ne (show cell ≠ q+j by omega),
      Function.update_of_ne (show cell ≠ quotientWritePtr by change cell ≠ 76;omega)]
  · intro cell lo hi
    by_cases hit : cell=q+j
    · subst cell
      simpa [out,recordedDigit] using bitRange
    · simp only [out,recordedDigit,Function.update_of_ne hit,
        Function.update_of_ne (show cell ≠ quotientWritePtr by change cell ≠ 76;omega)]
      exact good.heap cell lo hi

theorem recording_finish (P : Program) (base B : ℕ) (m : Memory)
    (loc : Occurs P base recordingBlock) (safe : StoreBound B m) :
    BoundedPath P ⟨base+80,m⟩ ⟨base+84,m⟩ 1 B := by
  apply jumpTo _ safe
  exact loc ⟨80,by decide⟩

end ANT.Ch4.InverseMachine
end

@[expose] public section

namespace ANT.Ch4.InverseMachine
open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety

private theorem scan_section_prefix :
    ∀ k < 5, (roundSection 13 62).getD (13+k) .halt =
      (scanPrefixWithExit 13 63).getD k .halt := by
  intro k hk
  interval_cases k <;> rfl

private theorem scan_section_column :
    Occurs (roundSection 13 62) (13+5)
      (columnBlock scanRemainder scanDivisor scanWidth scanDigit outerBit) := by
  intro i
  change Fin 44 at i
  fin_cases i <;> rfl

private theorem recording_frame {m : Memory} {q j k : ℕ} {bit : ℤ}
    (lo : k ≠ quotientWritePtr) (away : k ≠ q+j) :
    recordedDigit m q j bit k=m k := by
  simp [recordedDigit,Function.update_of_ne lo,Function.update_of_ne away]

private theorem scan_recorded {m : Memory} {q j a b u w t x d : ℕ} {bit : ℤ}
    (ready : ScanReady m a b u w t x d j)
    (sa : 259 ≤ a) (sb : 259 ≤ b) (su : 259 ≤ u)
    (sr : a+w ≤ q) (sd : b+w ≤ q) (sn : u+t ≤ q) :
    ScanReady (recordedDigit m q j bit) a b u w t x d j := by
  have lo (k : ℕ) (hk : k < 64) : recordedDigit m q j bit k=m k := by
    exact recording_frame (by change k ≠ 76; omega) (by omega)
  have hA (i : ℕ) (hi : i < w) : recordedDigit m q j bit (a+i)=m (a+i) :=
    recording_frame (by change a+i ≠ 76; omega) (by omega)
  have hD (i : ℕ) (hi : i < w) : recordedDigit m q j bit (b+i)=m (b+i) :=
    recording_frame (by change b+i ≠ 76; omega) (by omega)
  have val {base : ℕ} {M N : Memory} {k : ℕ} :
      (∀ i < k, M (base+i) = N (base+i)) → wordValue M base k=wordValue N base k := by
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro frame
      rw [wordValue,wordValue,frame _ (by omega),ih (fun i hi => frame i (by omega))]
  refine ⟨(lo _ (by decide)).trans ready.remPtr,(lo _ (by decide)).trans ready.divPtr,
    (lo _ (by decide)).trans ready.numPtr,(lo _ (by decide)).trans ready.activeWidth,
    (lo _ (by decide)).trans ready.left,?_,?_,(val hA).trans ready.remValue,
    (val hD).trans ready.divValue,?_⟩
  · intro i hi
    rw [hA i hi]
    exact ready.remBinary i hi
  · intro i hi
    rw [hD i hi]
    exact ready.divBinary i hi
  · intro i hi
    rw [recording_frame (by change u+i ≠ 76; omega) (by omega)]
    exact ready.numerals i hi

abbrev QuotientDigit (x d i : ℕ) : ℤ := ((x/d/2^i)%2 : ℕ)

def RecordingFrame (before after : Memory) (a w q t : ℕ) : Prop :=
  ∀ k, 32 ≤ k → k ≠ scanDigit → k ≠ scanCursor → k ≠ quotientWritePtr →
    (k < a ∨ a+w ≤ k) → (k < q ∨ q+t ≤ k) → after k = before k

set_option maxHeartbeats 2200000 in
theorem recording_scan (P : Program) (base a b u w t x d q L B stop j : ℕ) (m : Memory)
    (loc : Occurs P base recordingBlock) (banks : ScanBanks a b u w t)
    (ready : ScanReady m a b u w t x d j) (qreg : m quotientBaseReg = q)
    (aq : a+w ≤ q) (bq : b+w ≤ q) (uq : u+t ≤ q)
    (aBig : 259 ≤ a) (bBig : 259 ≤ b) (uBig : 259 ≤ u)
    (qRoom : q+t ≤ B) (qStop : q+t ≤ stop) (sep : 264+5*L < stop)
    (cap : 264+5*L ≤ B) (count : j ≤ t) (positive : 0<d) (bits : 2*(d:ℤ) ≤ 2^w)
    (good : RoundGood L stop B 13 m)
    (written : ∀ i, j ≤ i → i < t → m (q+i) = QuotientDigit x d i) :
    ∃ out, BoundedPath P ⟨base+13,m⟩ ⟨base+63,out⟩ (1+j*(23+32*w)) B ∧
      ScanReady out a b u w t x d 0 ∧ RoundGood L stop B 63 out ∧
      (∀ i < t, out (q+i)=QuotientDigit x d i) ∧ RecordingFrame m out a w q t := by
  have contents (i : ℕ) (hi : i < 80) (low : 13 ≤ i) (high : i < 62) :=
    recording_contents loc i hi (by omega : i ≠ 62)
  induction j generalizing m with
  | zero =>
    have fetch : (roundSection 13 62).getD 13 .halt =
        .branch .eq (.direct scanCursor) (.constant 0) 63 := scan_section_prefix 0 (by decide)
    have exit : run (roundSection 13 62) ⟨13,m⟩ 1 = some ⟨63,m⟩ := by
      change step (roundSection 13 62) ⟨13,m⟩ = some ⟨63,m⟩
      rw [step,fetch]
      simp [ANTLocal.IntRAM.read,comparison,ready.left]
    obtain ⟨path,safe⟩ := section_bounded_path contents sep cap good ⟨1,le_rfl,exit⟩
    exact ⟨m,by simpa [shiftState] using path,ready,safe,fun i hi => written i (by omega) hi,
      fun _ _ _ _ _ _ _ => rfl⟩
  | succ j ih =>
    have left : j < t := by omega
    obtain ⟨mid,column,midReady,midFrame,bit⟩ :=
      scanColumn_quotient_run (roundSection 13 62) 13 63 a b u w t x d j m scan_section_prefix
        scan_section_column banks ready left positive bits
    obtain ⟨path,midSafe⟩ := section_bounded_path contents sep cap good column
    have q0 : 259 ≤ q := by omega
    have midReg : mid quotientBaseReg = q := by
      exact (midFrame _ (by decide) (by decide) (by decide) (.inl (by change 73<a;omega))).trans qreg
    have bitRange : 0 ≤ QuotientDigit x d j ∧ QuotientDigit x d j ≤ 1 := by
      have h : x/d/2^j%2 < 2 := Nat.mod_lt _ (by decide)
      unfold QuotientDigit
      omega
    let new := recordedDigit mid q j (QuotientDigit x d j)
    obtain ⟨stored,newSafe⟩ := recording_store P base q j B stop L mid _ loc midReg midReady.left
      bit bitRange (by omega) (by omega) (by omega) midSafe
    have rewind : ScanReady new a b u w t x d j :=
      scan_recorded midReady aBig bBig uBig aq bq uq
    have regNew : new quotientBaseReg = q :=
      (recording_frame (by decide : quotientBaseReg ≠ quotientWritePtr)
        (by change 73 ≠ q+j; omega)).trans midReg
    have done (i : ℕ) (ni : j ≤ i) (hi : i < t) : new (q+i) = QuotientDigit x d i := by
      by_cases same : i=j
      · subst i
        simp [new,recordedDigit]
      · rw [show new (q+i)=mid (q+i) from recording_frame
          (by change q+i ≠ 76;omega) (by omega)]
        rw [midFrame (q+i) (by omega) (by change q+i ≠ 36;omega) (by change q+i ≠ 37;omega)
          (.inr (by omega))]
        exact written i (by omega) hi
    obtain ⟨out,loop,after,safe,full,frame⟩ := ih new rewind regNew (by omega) newSafe done
    refine ⟨out,?_,after,safe,full,?_⟩
    · have first : BoundedPath P ⟨base+13,m⟩ ⟨base+62,mid⟩ (19+32*w) B := by
        simpa [shiftState] using path
      have chain := boundedPath_trans first (boundedPath_trans stored loop)
      have clock : (19+32*w)+(4+(1+j*(23+32*w))) = 1+(j+1)*(23+32*w) := by ring
      exact clock ▸ chain
    · intro k lo dgt cur temp af qf
      exact (frame k lo dgt cur temp af qf).trans
        ((recording_frame temp (by rcases qf with h|h <;> omega)).trans (midFrame k lo dgt cur af))

end ANT.Ch4.InverseMachine
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision.StoreSafety

open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Multiplication TwoSquaresMachine.Timing

set_option maxRecDepth 8192 in
theorem roundSection_setup : Occurs (roundSection 0 13) 0 widthSetupBlock := by
  intro ⟨i,h⟩
  change i < 3 at h
  interval_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem roundSection_seed : Occurs (roundSection 0 13) 3 seedBlock := by
  intro ⟨i,h⟩
  change i < 10 at h
  interval_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem roundSection_trim : Occurs (roundSection 63 80) 63 trimBlock := by
  intro ⟨i,h⟩
  change i < 7 at h
  interval_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem roundSection_pad : Occurs (roundSection 63 80) 70 padRemainderBlock := by
  intro ⟨i,h⟩
  change i < 4 at h
  interval_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem roundSection_rotate : Occurs (roundSection 63 80) 74 rotateBanksBlock := by
  intro ⟨i,h⟩
  change i < 6 at h
  interval_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem roundSection_read_prefix :
    ∀ i<5, (roundSection 13 62).getD (13+i) .halt =
      (scanPrefixWithExit 13 63).getD i .halt := by
  intro i hi
  interval_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem roundSection_column :
    Occurs (roundSection 13 62) 18
      (columnBlock scanRemainder scanDivisor scanWidth scanDigit outerBit) := by
  intro ⟨i,h⟩
  change i < 44 at h
  interval_cases i <;> rfl

end ANT.Ch4.AdaptiveDivision.StoreSafety
end

@[expose] public section
namespace ANT.Ch4.InverseMachine

open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Multiplication TwoSquaresMachine.Timing
open AdaptiveDivision AdaptiveDivision.StoreSafety

set_option maxHeartbeats 1900000 in
/-- One physical Euclidean round with the original padded remainder banks and
a separate quotient bank. The only additional writes are the quotient digits
and the indirect-address scratch register. -/
theorem recording_round (P : Program) (base a b u L B x d : ℕ) (m : Memory)
    (loc : Occurs P base recordingBlock)
    (banks : TripleBanks a b u L) (window : BankWindow a b u L)
    (ready : RoundReady m a b u x d) (positive : 0 < d) (order : d ≤ x)
    (capacity : x.size + 2 ≤ L)
    (qreg : m quotientBaseReg = ((259 + 12*L : ℕ) : ℤ))
    (room : 259 + 15*L ≤ B)
    (binary : BinaryHeap (259+15*L) m) (safe : StoreBound B m) :
    let q := 259 + 12*L
    let stop := 259 + 15*L
    let t := x.size - d.size + 1
    let w := d.size + 1
    ∃ out,
      AdaptiveDivision.StoreSafety.BoundedPath P ⟨base,m⟩ ⟨base+84,out⟩ (21+13*w+t*(23+32*w)) B ∧
      RoundReady out u a b d (x%d) ∧ TripleBanks u a b L ∧ BankWindow u a b L ∧
      BinaryHeap stop out ∧ StoreBound B out ∧ out quotientBaseReg = (q : ℤ) ∧
      wordValue out q t = (↑(x/d) : ℤ) ∧
      (∀ i < t, out (q+i) = QuotientDigit x d i) ∧
      (∀ k, 64 ≤ k → k ≠ quotientWritePtr → (k < a ∨ a+L ≤ k) →
        (k < q ∨ q+t ≤ k) → out k=m k) := by
  let q := 259 + 12*L
  let stop := 259 + 15*L
  let t := x.size - d.size + 1
  let w := d.size + 1
  have dWidth : d.size ≤ x.size := Nat.size_le_size order
  have wL : w ≤ L := by dsimp [w]; omega
  have tL : t ≤ L := by dsimp [t]; omega
  have aLo := window.aLo
  have bLo := window.bLo
  have uLo := window.uLo
  have aHi := window.aHi
  have bHi := window.bHi
  have uHi := window.uHi
  have cap : 264+5*L ≤ B := by omega
  have sep : 264+5*L < stop := by dsimp [stop]; omega
  have aq : a+w ≤ q := by dsimp [q]; omega
  have bq : b+w ≤ q := by dsimp [q]; omega
  have uq : u+t ≤ q := by dsimp [q]; omega
  have qStop : q+t ≤ stop := by dsimp [q,stop]; omega
  have qRoom : q+t ≤ B := qStop.trans room
  have prepCode (i : ℕ) (hi : i < 80) (_ : 0 ≤ i) (lt : i < 13) :=
    recording_contents loc i hi (by omega : i ≠ 62)
  have suffixCode (i : ℕ) (hi : i < 80) (lo : 63 ≤ i) (_ : i < 80) :=
    recording_contents loc i hi (by omega : i ≠ 62)
  have init : RoundGood L stop B 0 m := roundGood_start ready window order capacity binary safe
  obtain ⟨start,pre,scReady,scBanks,reduced,fits,seedFrame⟩ :=
    adaptiveRound_prepare (roundSection 0 13) 0 a b u L x d m roundSection_setup
      roundSection_seed banks ready positive order capacity
  obtain ⟨preOK,startGood⟩ :=
    section_bounded_path (P:=P) (base:=base) (lo:=0) (hi:=13) prepCode sep cap init pre
  have beginPath : AdaptiveDivision.StoreSafety.BoundedPath P ⟨base,m⟩ ⟨base+13,start⟩ (7+7*w) B := by
    simpa only [shiftState,Nat.add_zero] using preOK
  have startPtr : start quotientBaseReg = (q:ℤ) := by
    refine (seedFrame _ (by decide) (by decide) (by decide) (by decide)
      (.inl (by change 73 < a; omega))).trans qreg
  obtain ⟨scanned,middle,scDone,doneGood,written,scanFrame⟩ :=
    recording_scan P base a b u w t x d q L B stop t start loc scBanks scReady startPtr
      aq bq uq aLo bLo uLo qRoom qStop sep cap le_rfl positive fits startGood
      (by intro i ti it; omega)
  have stillDivWidth : scanned divisorWidth = (d.size:ℤ) := by
    have came : scanned divisorWidth=start divisorWidth :=
      scanFrame _ (by decide) (by decide) (by decide) (by decide)
        (.inl (by change 41 < a;omega)) (.inl (by change 41 < q;dsimp [q];omega))
    have initSame : start divisorWidth=m divisorWidth :=
      seedFrame _ (by decide) (by decide) (by decide) (by decide)
        (.inl (by change 41 < a;omega))
    exact came.trans (initSame.trans ready.divWidth)
  have stillDivBits : PaddedBits scanned b d := by
    intro i hi
    have away : b+i < a ∨ a+w ≤ b+i := by
      rcases banks.remDiv with left|right
      · exact .inr (by omega)
      · exact .inl (by omega)
    have fromArgs : start (b+i)=m (b+i) :=
      seedFrame _ (by omega) (by change b+i ≠ 35;omega)
        (by change b+i ≠ 37;omega) (by change b+i ≠ 38;omega) away
    exact (scanFrame _ (by omega) (by change b+i ≠ 36;omega)
      (by change b+i ≠ 37;omega) (by change b+i ≠ 76;omega) away
      (.inl (by dsimp [q];omega))).trans (fromArgs.trans (ready.divisor i hi))
  obtain ⟨out,suffix,next,nextBanks,finishFrame⟩ :=
    adaptiveRound_finish (roundSection 63 80) 63 a b u L x d scanned roundSection_trim
      roundSection_pad roundSection_rotate banks positive order capacity scDone stillDivWidth stillDivBits
  obtain ⟨suffixOK,outGood⟩ :=
    section_bounded_path (P:=P) (base:=base) (lo:=63) (hi:=80) suffixCode sep cap doneGood suffix
  have endPath : AdaptiveDivision.StoreSafety.BoundedPath P ⟨base+63,scanned⟩ ⟨base+80,out⟩ (12+6*w) B := by
    simpa only [shiftState] using suffixOK
  have exit := recording_finish P base B out loc outGood.bound
  have run := boundedPath_trans (boundedPath_trans (boundedPath_trans beginPath middle) endPath) exit
  have unchanged (k : ℕ) (high : 64 ≤ k) (ptr : k ≠ quotientWritePtr)
      (orig : k < a ∨ a+L ≤ k) (qf : k < q ∨ q+t ≤ k) : out k=m k := by
    have away : k < a ∨ a+w ≤ k := by omega
    exact (finishFrame k (by change k ≠ 19;omega) (.inr (by omega)) orig).trans
      ((scanFrame k (by omega) (by change k ≠ 36;omega) (by change k ≠ 37;omega)
        ptr away qf).trans
      (seedFrame k (by omega) (by change k ≠ 35;omega) (by change k ≠ 37;omega)
        (by change k ≠ 38;omega) away))
  have lastPtr : out quotientBaseReg=(q:ℤ) := by
    exact (unchanged _ (by decide) (by decide) (.inl (by change 73 < a;omega))
      (.inl (by change 73 < q;dsimp [q];omega))).trans qreg
  have stored (i : ℕ) (hi : i < t) : out (q+i) = QuotientDigit x d i := by
    rw [finishFrame _ (by change q+i ≠ 19; dsimp [q];omega)
      (.inr (by dsimp [q];omega)) (.inr (by dsimp [q];omega))]
    exact written i hi
  have result : wordValue out q t=(↑(x/d):ℤ) := recordedQuotient_value out q x d t reduced stored
  have clock :
      (((7+7*w)+(1+t*(23+32*w)))+(12+6*w))+1 = 21+13*w+t*(23+32*w) := by ring
  refine ⟨out,clock ▸ run,next,nextBanks,
    ⟨uLo,aLo,bLo,uHi,aHi,bHi⟩,outGood.heap,outGood.bound,lastPtr,result,stored,unchanged⟩

end ANT.Ch4.InverseMachine
end

@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal ANTLocal.IntRAM

/-- Store only the magnitude in the bit array. The sign alternates once per
Euclidean division and can be represented by a single register. -/
def signedMagnitude (negative : Bool) (u : ℕ) : ℤ :=
  if negative then -(u : ℤ) else u

theorem signedMagnitude_subtract (negative : Bool) (u v q : ℕ) :
    signedMagnitude negative u - (q : ℤ) * signedMagnitude (!negative) v =
      signedMagnitude negative (u + q*v) := by
  cases negative <;> simp [signedMagnitude,Nat.cast_add,Nat.cast_mul] <;> ring

/-- The magnitude determinant controls the physical coefficient work width.
It is preserved even in the step that produces the zero remainder. -/
theorem magnitude_det_step (N x d u v : ℕ) (det : N=x*v+d*u) :
    N=d*(u+(x/d)*v)+(x%d)*v := by
  calc
    N = x*v+d*u := det
    _ = (((x%d)+d*(x/d))*v)+d*u := by rw [Nat.mod_add_div]
    _ = d*(u+(x/d)*v)+(x%d)*v := by ring

theorem magnitude_step_bounds (N x d u v : ℕ) (pos : 0<d) (order : d≤x)
    (det : N=x*v+d*u) : u≤N ∧ v≤N ∧ u+(x/d)*v≤N := by
  have us := Nat.le_mul_of_pos_left u pos
  have vs := Nat.le_mul_of_pos_left v (pos.trans_le order)
  have product := Nat.le_mul_of_pos_left (u+(x/d)*v) pos
  have next := magnitude_det_step N x d u v det
  omega

private theorem trace_length_two (a b : ℕ) : 2 ≤ (Euclid.trace a b).length := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases zero : b=0
    · subst b
      simp [Euclid.trace]
    · rw [Euclid.trace,dif_neg zero,List.length_cons,List.length_map]
      have := ih _ (Nat.mod_lt a (Nat.pos_of_ne_zero zero)) b
      omega

theorem divisions_step (a b : ℕ) (pos : 0<b) :
    Euclid.divisions a b = Euclid.divisions b (a%b)+1 := by
  unfold Euclid.divisions
  rw [Euclid.trace,dif_neg pos.ne',List.length_cons,List.length_map]
  have := trace_length_two b (a%b)
  omega

private theorem result_step (a b : ℕ) (pos : 0<b) :
    let r := Euclid.result b (a%b)
    Euclid.result a b = ⟨r.r,r.t,r.s-(a/b:ℕ)*r.t⟩ := by
  dsimp only
  let F (r : Euclid.Row) : Euclid.Row := ⟨r.r,r.t,r.s-(a/b:ℕ)*r.t⟩
  have trace : Euclid.trace a b =
      ⟨a,1,0⟩ :: (Euclid.trace b (a%b)).map F := by rw [Euclid.trace,dif_neg pos.ne']
  change (Euclid.trace a b).getD (Euclid.divisions a b) ⟨0,0,0⟩ =
    F (Euclid.result b (a%b))
  rw [trace,divisions_step a b pos]
  change ((Euclid.trace b (a%b)).map F).getD (Euclid.divisions b (a%b)) ⟨0,0,0⟩ = _
  have zero : F ⟨0,0,0⟩ = ⟨0,0,0⟩ := by simp [F]
  have h := List.getD_map (l := Euclid.trace b (a%b)) (n := Euclid.divisions b (a%b))
    (d := (⟨0,0,0⟩ : Euclid.Row)) F
  simpa only [zero,Euclid.result,Euclid.row] using h

private theorem result_zero (a : ℕ) : Euclid.result a 0 = ⟨a,1,0⟩ := by
  unfold Euclid.result Euclid.row Euclid.divisions
  simp [Euclid.trace]

/-- The forward Euclidean coefficient loop carries two unsigned bit arrays.
A true sign marks the previous coefficient negative, including zero. -/
def runMagnitudes (x d u v : ℕ) (negative : Bool) : ℕ × Bool :=
  if h : d=0 then (u,negative)
  else runMagnitudes d (x%d) v (u+(x/d)*v) (!negative)
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem runMagnitudes_signed (x d u v : ℕ) (negative : Bool) :
    let f := runMagnitudes x d u v negative
    signedMagnitude f.2 f.1 =
      (Euclid.result x d).s * signedMagnitude negative u +
        (Euclid.result x d).t * signedMagnitude (!negative) v := by
  induction d using Nat.strong_induction_on generalizing x u v negative with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      rw [runMagnitudes,dif_pos rfl,result_zero]
      simp
    · have pos := Nat.pos_of_ne_zero zero
      have smaller := Nat.mod_lt x pos
      rw [runMagnitudes,dif_neg zero,result_step x d pos]
      have recur := ih _ smaller d v (u+(x/d)*v) (!negative)
      dsimp only at recur ⊢
      rw [recur]
      simp only [Bool.not_not,←signedMagnitude_subtract negative u v (x/d)]
      ring

theorem runMagnitudes_initial (x d : ℕ) :
    let f := runMagnitudes x d 0 1 true
    signedMagnitude f.2 f.1 = (Euclid.result x d).t := by
  simpa [signedMagnitude] using runMagnitudes_signed x d 0 1 true

/-- The magnitude returned by the real loop stays inside the original modulus.
The extra assumption makes the zero-divisor branch use the saved bound from
the previous arithmetic pass. -/
theorem runMagnitudes_bounded (N x d u v : ℕ) (negative : Bool) (order : d≤x)
    (det : N=x*v+d*u) (before : u≤N) :
    (runMagnitudes x d u v negative).1 ≤ N := by
  induction d using Nat.strong_induction_on generalizing x u v negative with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      rw [runMagnitudes,dif_pos rfl]
      exact before
    · have p := Nat.pos_of_ne_zero zero
      have small := Nat.mod_lt x p
      rw [runMagnitudes,dif_neg zero]
      exact ih _ small d v (u+(x/d)*v) (!negative) small.le
        (magnitude_det_step N x d u v det) (magnitude_step_bounds N x d u v p order det).2.1

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal ANTLocal.IntRAM AdaptiveDivision

/-- This is the quotient bit written by one restoring column. The column's
remainders are represented as natural integers, even though its registers
contain integer-valued binary digits. -/
def columnQuotientBit (x d j : ℕ) : ℕ :=
  if 2*((x/2^(j+1))%d)+(x/2^j)%2 < d then 0 else 1

theorem columnQuotientBit_binary (x d j : ℕ) :
    columnQuotientBit x d j = 0 ∨ columnQuotientBit x d j = 1 := by
  unfold columnQuotientBit
  split <;> simp

theorem columnQuotientBit_integer (x d j : ℕ) :
    ((columnQuotientBit x d j : ℕ) : ℤ) =
      (if (2:ℤ) * (((x/2^(j+1))%d:ℕ):ℤ) + (((x/2^j)%2:ℕ):ℤ) < d then 0 else 1) := by
  have guard : (2:ℤ) * (((x/2^(j+1))%d:ℕ):ℤ) + (((x/2^j)%2:ℕ):ℤ) < d ↔
      2*((x/2^(j+1))%d)+(x/2^j)%2 < d := by exact_mod_cast Iff.rfl
  simp only [columnQuotientBit,guard]
  split <;> simp

/-- Before this iteration the quotient prefix is computed from the truncated
high numerator. Appending the emitted physical bit gives the next prefix. -/
theorem quotientPrefix_advance (x d j : ℕ) (positive : 0<d) :
    (x/2^j)/d = 2*((x/2^(j+1))/d) + columnQuotientBit x d j := by
  let p := x/2^(j+1)
  let q := p/d
  let r := p%d
  let bit := (x/2^j)%2
  let state := restoreBit d bit (q,r)
  have decoded : p=q*d+r := by
    calc
      p = p%d + d*(p/d) := (Nat.mod_add_div p d).symm
      _ = q*d+r := by unfold q r;ring
  have step := restoreBit_correct d bit q r (Nat.mod_lt p positive) (Nat.mod_lt _ (by decide))
  have next : x/2^j=state.1*d+state.2 := by
    rw [nextPrefix x j]
    change 2*p+bit=_
    rw [decoded]
    exact step.1
  have first : (x/2^j)/d=state.1 := by
    rw [next,Nat.add_comm,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt step.2,Nat.zero_add]
  rw [first]
  unfold state restoreBit columnQuotientBit
  dsimp only [q,r,bit,p]
  split <;> simp

/-- The actual streamed product is the current quotient prefix times the
current coefficient magnitude. Both the doubled intermediate and the
coefficient sum fit below the original modulus. -/
theorem streamedMagnitude_advance (N x d u v j : ℕ) (positive : 0<d) (order : d≤x)
    (det : N=x*v+d*u) :
    let old := ((x/2^(j+1))/d)*v
    let digit := columnQuotientBit x d j
    let new := 2*old+digit*v
    new = ((x/2^j)/d)*v ∧
      2*old ≤ N ∧ new ≤ N ∧ u+new ≤ N := by
  let old := ((x/2^(j+1))/d)*v
  let bit := columnQuotientBit x d j
  let new := 2*old+bit*v
  have written : new=((x/2^j)/d)*v := by
    rw [quotientPrefix_advance x d j positive]
    unfold new old bit
    ring
  have trunc : x/2^j ≤ x := Nat.div_le_self ..
  have partWidth : (x/2^j)/d ≤ x/d := Nat.div_le_div_right trunc
  have scaled := Nat.mul_le_mul_right v partWidth
  have bounded := (magnitude_step_bounds N x d u v positive order det).2.2
  rw [←written] at scaled
  change new=_ ∧ 2*old≤N ∧ new≤N ∧ u+new≤N
  have doubled : 2*old≤new := by unfold new;omega
  exact ⟨written,by omega,by omega,by omega⟩

/-- At the start of the adaptive scan the copied high prefix is strictly
below the divisor, so no quotient bit has yet been set. -/
theorem quotientPrefix_seed (x d : ℕ) (positive : 0<d) (order : d≤x) :
    ((x/2^(x.size-d.size+1))/d)=0 := by
  have ha := positive.trans_le order
  have skipped := (euclidean_division_column_width x d positive order).1
  rw [bitLength_nat_pos x ha,bitLength_nat_pos d positive] at skipped
  exact Nat.div_eq_of_lt skipped

/-- The recorded quotient tape contains every significant quotient bit. -/
theorem quotient_fits_columns (x d : ℕ) (positive : 0<d) (order : d≤x) :
    x/d < 2^(x.size-d.size+1) := by
  let t := x.size-d.size+1
  have seed := (euclidean_division_column_width x d positive order).1
  rw [bitLength_nat_pos x (positive.trans_le order),bitLength_nat_pos d positive] at seed
  have upper := (Nat.div_lt_iff_lt_mul (show 0<2^t by positivity)).mp seed
  exact (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [t,Nat.mul_comm] using upper)

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal ANTLocal.IntRAM AdaptiveDivision

/-- Number of quotient bits actually read by the width-adaptive scan, summed
over all divisions. Extra fixed-width coefficient work is charged per bit. -/
def quotientColumns (x d : ℕ) : ℕ :=
  if h : d=0 then 0
  else x.size-d.size+1 + quotientColumns d (x%d)
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem quotientColumns_exact (x d : ℕ) (order : d≤x) :
    quotientColumns x d = x.size-(Nat.gcd x d).size + Euclid.divisions x d := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      simp [quotientColumns,Euclid.divisions,Euclid.trace]
    · have positive := Nat.pos_of_ne_zero zero
      have smaller := Nat.mod_lt x positive
      have next := ih _ smaller d smaller.le
      have same : Nat.gcd d (x%d)=Nat.gcd x d := by
        rw [Nat.gcd_comm d,←Nat.gcd_rec,Nat.gcd_comm d x]
      have oldWidth := Nat.size_le_size order
      have gcdWidth : (Nat.gcd x d).size≤d.size := by
        rw [←same]
        exact Nat.size_le_size (Nat.gcd_le_left (x%d) positive)
      rw [quotientColumns,dif_neg zero,next,divisions_step x d positive,same]
      omega

theorem quotientColumns_le (x d : ℕ) (order : d≤x) :
    quotientColumns x d ≤ 3*bitLength x+1 := by
  have stages := euclid_trace_length_le x d order
  have max := Nat.size_le_size order
  have wx : x.size≤bitLength (x:ℤ) := by
    simp only [bitLength,Int.natAbs_natCast]
    exact Nat.le_max_right _ _
  rw [quotientColumns_exact x d order]
  unfold Euclid.divisions
  omega

theorem divisions_le_quotientColumns (x d : ℕ) (order : d≤x) :
    Euclid.divisions x d ≤ quotientColumns x d := by
  rw [quotientColumns_exact x d order]
  omega

/-- Each full coefficient pass is charged to one quotient column, or to the
once-per-Euclidean-division cost. The weighted total is at most quadratic in
the initial input width. The base guard is counted once. -/
def inverseLoopClock (perBit perRound W x d : ℕ) : ℕ :=
  if h : d=0 then 1
  else actualRoundClock x d + perBit*W*(x.size-d.size+1) + perRound*W +
    inverseLoopClock perBit perRound W d (x%d)
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem inverseLoopClock_exact (perBit perRound W x d : ℕ) :
    inverseLoopClock perBit perRound W x d =
      euclidMachineClock x d +
        perBit*W*quotientColumns x d + perRound*W*Euclid.divisions x d := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      simp [inverseLoopClock,euclidMachineClock,quotientColumns,Euclid.divisions,Euclid.trace]
    · have positive := Nat.pos_of_ne_zero zero
      have smaller := Nat.mod_lt x positive
      have baseClock : euclidMachineClock x d =
          actualRoundClock x d + euclidMachineClock d (x%d) := by
        rw [euclidMachineClock,dif_neg zero]
      have colsClock : quotientColumns x d = x.size-d.size+1+quotientColumns d (x%d) := by
        rw [quotientColumns,dif_neg zero]
      rw [inverseLoopClock,dif_neg zero,ih _ smaller,baseClock,colsClock,divisions_step x d positive]
      ring

theorem inverseLoopClock_le (perBit perRound W x d : ℕ) (order : d≤x) :
    inverseLoopClock perBit perRound W x d ≤
      1+792*bitLength x*bitLength d+(perBit+perRound)*W*(3*bitLength x+1) := by
  rw [inverseLoopClock_exact]
  calc
    _ ≤ (1+792*bitLength x*bitLength d) +
        perBit*W*(3*bitLength x+1) + perRound*W*(3*bitLength x+1) :=
      Nat.add_le_add (Nat.add_le_add (euclidMachineClock_le x d order)
        (Nat.mul_le_mul_left _ (quotientColumns_le x d order)))
        (Nat.mul_le_mul_left _ ((divisions_le_quotientColumns x d order).trans
          (quotientColumns_le x d order)))
    _ = _ := by ring

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal

/-- On strictly decreasing remainders, x≥2 before every division. The
saved current coefficient immediately has the stronger half-modulus bound
that will be needed at the next loop entry. -/
theorem magnitude_half_for_next (N x d u v : ℕ) (pos : 0<d) (strict : d<x)
    (det : N=x*v+d*u) : 2*v≤N := by
  have h := Nat.mul_le_mul_right v (show 2≤x by omega)
  omega

theorem runMagnitudes_half (N x d u v : ℕ) (negative : Bool) (strict : d<x)
    (det : N=x*v+d*u) (before : 2*u≤N) :
    2*(runMagnitudes x d u v negative).1 ≤ N := by
  induction d using Nat.strong_induction_on generalizing x u v negative with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      rw [runMagnitudes,dif_pos rfl]
      exact before
    · have p := Nat.pos_of_ne_zero zero
      have small := Nat.mod_lt x p
      rw [runMagnitudes,dif_neg zero]
      exact ih _ small d v (u+(x/d)*v) (!negative) small
        (magnitude_det_step N x d u v det) (magnitude_half_for_next N x d u v p strict det)

theorem runMagnitudes_output_nonzero (x d u v : ℕ) (negative : Bool) (order : d≤x)
    (current : 0<v) (havePrevious : 0<u ∨ 0<d) :
    0 < (runMagnitudes x d u v negative).1 := by
  induction d using Nat.strong_induction_on generalizing x u v negative with
  | h d ih =>
    by_cases z : d=0
    · subst d
      rw [runMagnitudes,dif_pos rfl]
      exact havePrevious.resolve_right (by simp)
    · have p := Nat.pos_of_ne_zero z
      have first := Nat.div_pos order p
      have product : 0 < (x/d)*v := Nat.mul_pos first current
      have smaller := Nat.mod_lt x p
      rw [runMagnitudes,dif_neg z]
      exact ih _ smaller d v (u+(x/d)*v) (!negative) smaller.le (by omega) (.inl current)

/-- The signed result can be read from its unsigned magnitude via at most
one binary subtraction. The zero-magnitude edge case emits zero. -/
theorem inverseMod_from_magnitude (n b : ℕ) (positive : 0<n) (smaller : b<n) :
    let c := runMagnitudes n b 0 1 true
    2*c.1≤n ∧ inverseMod n b =
      (if c.2 && c.1 != 0 then ((n-c.1:ℕ):ℤ) else (c.1:ℤ)) := by
  dsimp only
  let c := runMagnitudes n b 0 1 true
  have initial : n=n*1+b*0 := by simp
  have half := runMagnitudes_half n n b 0 1 true smaller initial (by simp)
  have fit : c.1<n := by dsimp [c];omega
  have eq := runMagnitudes_initial n b
  change signedMagnitude c.2 c.1=(Euclid.result n b).t at eq
  refine ⟨half,?_⟩
  change (Euclid.result n b).t%(n:ℤ)=_
  rw [←eq]
  change signedMagnitude c.2 c.1%(n:ℤ)=
    (if c.2 && c.1 != 0 then ((n-c.1:ℕ):ℤ) else (c.1:ℤ))
  cases sign : c.2 with
  | false =>
    have h : (c.1:ℤ)%(n:ℤ)=(c.1:ℤ) := Int.emod_eq_of_lt (by positivity) (by omega)
    simpa [signedMagnitude] using h
  | true =>
    by_cases zero : c.1=0
    · simp [signedMagnitude,zero]
    · have same : (-(c.1:ℤ)+(n:ℤ))%(n:ℤ)=(-(c.1:ℤ))%(n:ℤ) := by rw [Int.add_emod];simp
      have take : (-(c.1:ℤ)+(n:ℤ))%(n:ℤ)=-(c.1:ℤ)+(n:ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      simp only [signedMagnitude,if_true]
      have zBool : (c.1 != 0)=true := by simp [zero]
      simp only [Bool.true_and,zBool,if_true]
      rw [←same,take,Int.natCast_sub fit.le]
      ring

theorem inverseMod_from_positive_magnitude (n b : ℕ) (positive : 0<b) (smaller : b<n) :
    let c := runMagnitudes n b 0 1 true
    0<c.1 ∧ 2*c.1≤n ∧ inverseMod n b =
      (if c.2 then ((n-c.1:ℕ):ℤ) else (c.1:ℤ)) := by
  have c := runMagnitudes_output_nonzero n b 0 1 true smaller.le (by decide) (.inr positive)
  have h := inverseMod_from_magnitude n b (positive.trans smaller) smaller
  simpa [Nat.ne_of_gt c,c] using h

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal.IntRAM TwoSquaresMachine.Timing

theorem binary_word_range (m : Memory) (base w : ℕ)
    (digits : ∀ i<w, m (base+i)=0 ∨ m (base+i)=1) :
    0 ≤ wordValue m base w ∧ wordValue m base w < 2^w := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
    have prev := ih (fun i hi => digits i (by omega))
    have hp : (0:ℤ)<2^w := by positivity
    obtain zero|one := digits w (by omega)
    · rw [wordValue,zero,mul_zero,add_zero,pow_succ]
      omega
    · rw [wordValue,one,mul_one,pow_succ]
      omega

private theorem shift_identity {m out : Memory} {base w : ℕ}
    (shift : ∀ i<w, out (base+i)=if i=0 then 0 else m (base+(i-1))) :
    wordValue out base w + 2^w*(if w=0 then (0:ℤ) else m (base+(w-1))) =
        2 * wordValue m base w := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
    have prev := ih (fun i hi => shift i (by omega))
    have cur := shift w (by omega)
    simp only [Nat.add_one_sub_one, Nat.add_one_ne_zero, ite_false, wordValue, pow_succ]
    rw [cur]
    linear_combination prev

/-- The verified shift's discarded bit is zero when the doubled prefix fits
in the chosen coefficient width. This uses the actual emitted digit array. -/
theorem shiftedWord_exact {m out : Memory} {base w : ℕ}
    (digits : ∀ i<w, m (base+i)=0 ∨ m (base+i)=1)
    (shift : ∀ i<w, out (base+i)=if i=0 then 0 else m (base+(i-1)))
    (fit : 2*wordValue m base w < 2^w) :
    wordValue out base w = 2*wordValue m base w := by
  by_cases wz : w=0
  · subst w
    simp [wordValue]
  have edited : ∀ i<w, out (base+i)=0 ∨ out (base+i)=1 := by
    intro i hi
    rw [shift i hi]
    split
    · simp
    · exact digits _ (by omega)
  have nonneg := (binary_word_range out base w edited).1
  have step := shift_identity shift
  rw [if_neg wz] at step
  obtain hz|ho := digits (w-1) (by omega)
  · simpa [hz] using step
  · rw [ho,mul_one] at step
    omega

/-- A carry bit of zero is forced whenever the exact addition fits the bank. -/
theorem addedWord_exact {out : Memory} {dest w : ℕ} {x y : ℤ}
    (bits : ∀ i<w, out (dest+i)=0 ∨ out (dest+i)=1)
    (carry : out TwoSquaresMachine.Assembly.carry=0 ∨ out TwoSquaresMachine.Assembly.carry=1)
    (equation : wordValue out dest w + 2^w*out TwoSquaresMachine.Assembly.carry = x+y)
    (fit : x+y < 2^w) : wordValue out dest w = x+y := by
  have nonneg := (binary_word_range out dest w bits).1
  rcases carry with hz|ho
  · simpa [hz] using equation
  · rw [ho,mul_one] at equation
    omega

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine
open ANTLocal.IntRAM

theorem afterCoefficientClock_le (t W : ℕ) (w : 1≤W) :
    16+20*W+t*(12+23*W) ≤ 35*W*t+36*W := by
  have perBit : 12+23*W≤35*W := by omega
  have fixed : 16+20*W≤36*W := by omega
  calc
    _ ≤ 36*W+t*(35*W) := Nat.add_le_add fixed (Nat.mul_le_mul_left _ perBit)
    _ = _ := by ring

theorem inverseLoopClock_quadratic (perBit perRound W x d D : ℕ) (order : d≤x)
    (size : W≤D*bitLength (x:ℤ)) :
    inverseLoopClock perBit perRound W x d ≤
      (793+4*(perBit+perRound)*D)*(bitLength (x:ℤ))^2 := by
  let X := bitLength (x:ℤ)
  let Y := bitLength (d:ℤ)
  let charge := perBit+perRound
  have before : 1≤X := Nat.le_max_left _ _
  have noWider : Y≤X := by
    simp only [X,Y,bitLength,Int.natAbs_natCast]
    exact max_le_max le_rfl (Nat.size_le_size order)
  have basic : 792*X*Y≤792*X*X := Nat.mul_le_mul_left _ noWider
  have more : 3*X+1≤4*X := by omega
  have replaceWidth : charge*W≤charge*(D*X) := Nat.mul_le_mul_left _ size
  have extra : charge*W*(3*X+1)≤(charge*(D*X))*(4*X) :=
    Nat.mul_le_mul replaceWidth more
  have sq : 1≤X*X := by simpa using Nat.mul_le_mul before before
  calc
    _ ≤ 1+792*X*Y+charge*W*(3*X+1) := inverseLoopClock_le perBit perRound W x d order
    _ ≤ X*X+(792*X*X)+(charge*(D*X))*(4*X) :=
      Nat.add_le_add (Nat.add_le_add sq basic) extra
    _ = _ := by unfold charge;ring

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision.StoreSafety

private def SafeExact (P : Program) (s t : State) (n B : ℕ) : Prop :=
  run P s n = some t ∧
    ∀ e ≤ n, ∀ v, run P s e = some v → StoreBound B v.memory

private theorem joinRun {P : Program} {s : State} (a b : ℕ) :
    run P s (a+b) = (run P s a).bind fun t => run P t b := by
  induction b with
  | zero => cases run P s a <;> rfl
  | succ k ih => rw [Nat.add_succ,run,ih]; simp [Option.bind_assoc,run]

private theorem safeExact_append {P : Program} {s t u : State} {a b B : ℕ}
    (r : SafeExact P s t a B) (q : SafeExact P t u b B) : SafeExact P s u (a+b) B := by
  refine ⟨by rw [joinRun,r.1,Option.bind_some]; exact q.1,?_⟩
  intro e size v ray
  by_cases short : e ≤ a
  · exact r.2 _ short _ ray
  · rw [show e=a+(e-a) by omega,joinRun,r.1,Option.bind_some] at ray
    exact q.2 _ (by omega) _ ray

private theorem safeTick {P : Program} {s t : State} {B : ℕ}
    (r : step P s = some t) (before : StoreBound B s.memory) (after : StoreBound B t.memory) :
    SafeExact P s t 1 B := by
  refine ⟨r,?_⟩
  intro e size v ray
  have eq : e=0 ∨ e=1 := by omega
  rcases eq with rfl|rfl
  · have eq := Option.some.inj ray
    subst v
    exact before
  · change step P s = some v at ray
    have eq := Option.some.inj (ray.symm.trans r)
    subst v
    exact after

private theorem shift_store_bound (P : Program) (pc bank base w B : ℕ) (m : Memory)
    (loc : Occurs P pc (shiftOne bank (imm 0))) (bankLarge : 32 ≤ bank) (bankBelow : bank<base)
    (bankPtr : m bank=(base:ℤ)) (width : m span=(w:ℤ))
    (room : base+w ≤ B) (before : StoreBound B m) :
    ∀ e ≤ 3+8*w, ∀ v, run P ⟨pc,m⟩ e = some v → StoreBound B v.memory := by
  have f0 : P.getD pc .halt = .arithmetic .add (imm 0) (imm 0) (.direct carry) := loc ⟨0,by change 0 < 10; decide⟩
  have f1 : P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct lane) := loc ⟨1,by change 1 < 10; decide⟩
  have f2 : P.getD (pc+2) .halt = .branch .ge (reg lane) (reg span) (pc+10) := loc ⟨2,by change 2 < 10; decide⟩
  have f3 : P.getD (pc+3) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) := loc ⟨3,by change 3 < 10; decide⟩
  have f4 : P.getD (pc+4) .halt = .arithmetic .add (ind ptr) (imm 0) (.direct xDigit) := loc ⟨4,by change 4 < 10; decide⟩
  have f5 : P.getD (pc+5) .halt = .arithmetic .add (reg bank) (reg lane) (.direct ptr) := loc ⟨5,by change 5 < 10; decide⟩
  have f6 : P.getD (pc+6) .halt = .arithmetic .add (reg carry) (imm 0) (.indirect ptr) := loc ⟨6,by change 6 < 10; decide⟩
  have f7 : P.getD (pc+7) .halt = .arithmetic .add (reg xDigit) (imm 0) (.direct carry) := loc ⟨7,by change 7 < 10; decide⟩
  have f8 : P.getD (pc+8) .halt = .arithmetic .add (reg lane) (imm 1) (.direct lane) := loc ⟨8,by change 8 < 10; decide⟩
  have f9 : P.getD (pc+9) .halt = .branch .eq (imm 0) (imm 0) (pc+2) := loc ⟨9,by change 9 < 10; decide⟩
  have near (j : ℕ) (hi : j ≤ w) : (((base+j:ℕ):ℤ).natAbs) ≤ B := by rw [Int.natAbs_natCast]; omega
  have laneRoom (j : ℕ) (hi : j ≤ w) : (j:ℤ).natAbs ≤ B := by rw [Int.natAbs_natCast]; omega
  have lowBank (i : ℕ) (small : i<32) : bank ≠ i := by omega
  have addrBank (i : ℕ) : bank ≠ base+i := by omega
  have oneColumn (j : ℕ) (hi : j<w) (s : Memory) (sPtr : s bank=(base:ℤ))
      (sSpan : s span=(w:ℤ)) (sLane : s lane=(j:ℤ)) (sSafe : StoreBound B s) :
      ∃ out, SafeExact P ⟨pc+2,s⟩ ⟨pc+2,out⟩ 8 B ∧
        out bank=(base:ℤ) ∧ out span=(w:ℤ) ∧ out lane=((j+1:ℕ):ℤ) := by
    let i := base+j
    let address1 := Function.update s ptr (i:ℤ)
    let snapshot := Function.update address1 xDigit (s i)
    let address2 := Function.update snapshot ptr (i:ℤ)
    let write := Function.update address2 i (s carry)
    let carryNext := Function.update write carry (s i)
    let out := Function.update carryNext lane ((j+1:ℕ):ℤ)
    have iLarge : 32 ≤ i := by dsimp [i];omega
    have p19 : i ≠ ptr := by change i ≠ 19; omega
    have p18 : carry ≠ i := by change 18 ≠ i; omega
    have p15 : xDigit ≠ i := by change 15 ≠ i; omega
    have p13 : lane ≠ i := by change 13 ≠ i; omega
    have p5 : span ≠ i := by change 5 ≠ i; omega
    have c1 : StoreBound B address1 := boundedUpdate sSafe (near j hi.le)
    have c2 : StoreBound B snapshot := boundedUpdate c1 (sSafe i)
    have c3 : StoreBound B address2 := boundedUpdate c2 (near j hi.le)
    have c4 : StoreBound B write := boundedUpdate c3 (sSafe carry)
    have c5 : StoreBound B carryNext := boundedUpdate c4 (sSafe i)
    have c6 : StoreBound B out := boundedUpdate c5 (laneRoom (j+1) (by omega))
    have r2 : step P ⟨pc+2,s⟩ = some ⟨pc+3,s⟩ := by
      rw [step,f2]
      simp [ANTLocal.IntRAM.read,comparison,sSpan,sLane,show ¬w ≤ j by omega]
    have r3 : step P ⟨pc+3,s⟩ = some ⟨pc+4,address1⟩ := by
      rw [step,f3]
      simp [ANTLocal.IntRAM.read,address,arithmetic,address1,sPtr,sLane,i]
    have r4 : step P ⟨pc+4,address1⟩ = some ⟨pc+5,snapshot⟩ := by
      have p : address1 ptr=(i:ℤ) := by simp [address1]
      have r : ANTLocal.IntRAM.read address1 (.indirect ptr)=some (s i) := by
        rw [ANTLocal.IntRAM.read,p,if_pos (Int.natCast_nonneg _),
          show (i:ℤ).toNat=i by omega]
        simp only [address1,Function.update_of_ne p19]
      rw [step,f4]
      simp only [r]
      simp [ANTLocal.IntRAM.read,address,arithmetic,snapshot]
    have r5 : step P ⟨pc+5,snapshot⟩ = some ⟨pc+6,address2⟩ := by
      have bank : snapshot bank=(base:ℤ) := by
        simp only [snapshot,address1,Function.update_of_ne (lowBank xDigit (by decide)),
          Function.update_of_ne (lowBank ptr (by decide)),sPtr]
      have cursor : snapshot lane=(j:ℤ) := by simp [snapshot,address1,lane,ptr,xDigit,sLane]
      rw [step,f5]
      simp [ANTLocal.IntRAM.read,address,arithmetic,address2,bank,cursor,i]
    have r6 : step P ⟨pc+6,address2⟩ = some ⟨pc+7,write⟩ := by
      have base' : address2 ptr=(i:ℤ) := by simp [address2]
      have target : address address2 (.indirect ptr)=some i := by
        rw [address,base',if_pos (Int.natCast_nonneg _),show (i:ℤ).toNat=i by omega]
      have input : address2 carry=s carry := by simp [address2,snapshot,address1,carry,xDigit,ptr]
      rw [step,f6]
      simp only [target]
      simp [ANTLocal.IntRAM.read,arithmetic,input,write]
    have r7 : step P ⟨pc+7,write⟩ = some ⟨pc+8,carryNext⟩ := by
      have digit : write xDigit=s i := by simp [write,address2,snapshot,ptr,xDigit,p15]
      rw [step,f7]
      simp [ANTLocal.IntRAM.read,address,arithmetic,digit,carryNext]
    have r8 : step P ⟨pc+8,carryNext⟩ = some ⟨pc+9,out⟩ := by
      have cursor : carryNext lane=(j:ℤ) := by
        simp only [carryNext,write,address2,snapshot,address1,Function.update_of_ne p13,
          Function.update_of_ne (by decide : lane ≠ carry),
          Function.update_of_ne (by decide : lane ≠ ptr),
          Function.update_of_ne (by decide : lane ≠ xDigit),sLane]
      rw [step,f8]
      simp [ANTLocal.IntRAM.read,address,arithmetic,cursor,out]
    have r9 : step P ⟨pc+9,out⟩ = some ⟨pc+2,out⟩ := by
      rw [step,f9]
      simp [ANTLocal.IntRAM.read,comparison]
    have q3 := safeExact_append (safeTick r2 sSafe sSafe) (safeTick r3 sSafe c1)
    have q4 := safeExact_append q3 (safeTick r4 c1 c2)
    have q5 := safeExact_append q4 (safeTick r5 c2 c3)
    have q6 := safeExact_append q5 (safeTick r6 c3 c4)
    have q7 := safeExact_append q6 (safeTick r7 c4 c5)
    have q8 := safeExact_append q7 (safeTick r8 c5 c6)
    have q9 := safeExact_append q8 (safeTick r9 c6 c6)
    refine ⟨out,q9,?_,?_,by simp [out]⟩
    · have disjoint : bank ≠ i := addrBank j
      simp only [out,carryNext,write,address2,snapshot,address1,Function.update_of_ne disjoint,
        Function.update_of_ne (lowBank lane (by decide)),Function.update_of_ne (lowBank carry (by decide)),
        Function.update_of_ne (lowBank ptr (by decide)),Function.update_of_ne (lowBank xDigit (by decide)),
        sPtr]
    · simp only [out,carryNext,write,address2,snapshot,address1,Function.update_of_ne p5,
        Function.update_of_ne (by decide : span ≠ lane),Function.update_of_ne (by decide : span ≠ ptr),
        Function.update_of_ne (by decide : span ≠ xDigit),Function.update_of_ne (by decide : span ≠ carry),sSpan]
  have walk (remaining j : ℕ) (eq : j+remaining=w) (s : Memory)
      (a : s bank=(base:ℤ)) (b : s span=(w:ℤ)) (c : s lane=(j:ℤ)) (cap : StoreBound B s) :
      ∃ out, SafeExact P ⟨pc+2,s⟩ ⟨pc+10,out⟩ (1+8*remaining) B := by
    induction remaining generalizing j s with
    | zero =>
      have same : j=w := by omega
      have final : step P ⟨pc+2,s⟩=some ⟨pc+10,s⟩ := by
        rw [step,f2]
        simp [ANTLocal.IntRAM.read,comparison,b,c,same]
      exact ⟨s, by simpa only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using safeTick final cap cap⟩
    | succ remaining ih =>
      obtain ⟨mid,first,ap,bp,cp⟩ := oneColumn j (by omega) s a b c cap
      have midBound := first.2 8 le_rfl ⟨pc+2,mid⟩ first.1
      obtain ⟨out,last⟩ := ih (j+1) (by omega) mid ap bp cp midBound
      have clock : 8+(1+8*remaining)=1+8*(remaining+1) := by omega
      exact ⟨out, clock ▸ safeExact_append first last⟩
  let m0 := Function.update m carry 0
  let m1 := Function.update m0 lane 0
  have b0 : StoreBound B m0 := boundedUpdate before (by simp)
  have b1 : StoreBound B m1 := boundedUpdate b0 (by simp)
  have s0 : step P ⟨pc,m⟩=some ⟨pc+1,m0⟩ := by
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,m0]
  have s1 : step P ⟨pc+1,m0⟩=some ⟨pc+2,m1⟩ := by
    rw [step,f1]
    simp [ANTLocal.IntRAM.read,address,arithmetic,m1]
  have a : m1 bank=(base:ℤ) := by
    simp only [m1,m0,Function.update_of_ne (lowBank lane (by decide)),
      Function.update_of_ne (lowBank carry (by decide)),bankPtr]
  have b : m1 span=(w:ℤ) := by simp [m1,m0,span,carry,lane,width]
  obtain ⟨out,last⟩ := walk w 0 (by omega) m1 a b (by simp [m1]) b1
  have all := safeExact_append (safeExact_append (safeTick s0 before b0) (safeTick s1 b0 b1)) last
  have ticks : 1+1+(1+8*w)=3+8*w := by omega
  rw [ticks] at all
  exact all.2

/-- The existing zero-fill shift, with a proof of all intermediate machine
cell bounds. The final array is unchanged from the verified functional shift. -/
theorem coefficientShift_run (P : Program) (pc bank base w B : ℕ) (m : Memory)
    (loc : Occurs P pc (shiftOne bank (imm 0))) (bankLarge : 32 ≤ bank) (bankBelow : bank<base)
    (baseLarge : 64 ≤ base) (bankPtr : m bank=(base:ℤ)) (width : m span=(w:ℤ))
    (room : base+w ≤ B) (before : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+10,out⟩ (3+8*w) B ∧ moveFrame m out base w ∧
      ∀ i<w, out (base+i)=if i=0 then 0 else m (base+(i-1)) := by
  obtain ⟨out,route,frame,digits⟩ := shift_zero_run P pc bank base w m loc bankLarge bankBelow
    baseLarge bankPtr width
  obtain ⟨fuel,time,run⟩ := route
  refine ⟨out,⟨fuel,time,run,?_⟩,frame,digits⟩
  intro e eTime v execute
  exact shift_store_bound P pc bank base w B m loc bankLarge bankBelow bankPtr width room before
    e (eTime.trans time) v execute

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision.StoreSafety

abbrev coeffPrevious := 69
abbrev coeffSign := 70
abbrev coeffQuotient := 73
abbrev coeffCount := 74
abbrev coeffCursor := 75
abbrev coeffWidth := 82
abbrev coeffCurrent := 92
abbrev coeffNext := 93
abbrev coeffSaved := 94

def coeffColumnPrelude : ANTLocal.IntRAM.Program :=
  [.arithmetic .sub (.direct coeffCursor) (.constant 1) (.direct coeffCursor),
   .arithmetic .add (.direct coeffQuotient) (.direct coeffCursor) (.direct ptr),
   .arithmetic .add (.indirect ptr) (.constant 0) (.direct outerBit)]

/-- Read one stored quotient digit, double the accumulator, and add the
current coefficient exactly when that digit is one. -/
def coefficientColumn : Block :=
  ⟨31, fun pc =>
    coeffColumnPrelude.map Instr.deterministic ++
      ((shiftOne coeffNext (imm 0)).emit (pc+3) ++
        [.deterministic (.branch .eq (.direct outerBit) (.constant 0) (pc+31))] ++
        (combine false coeffNext coeffCurrent coeffNext).emit (pc+14))⟩

def coefficientLoop : Block := loopUntil .eq (.direct coeffCursor) (.constant 0) coefficientColumn

def CoeffFrame (m out : Memory) (a W : ℕ) : Prop :=
  ∀ i, 32 ≤ i → i ≠ coeffCursor → (i<a ∨ a+W ≤ i) → out i=m i

structure CoeffReplayReady (m : Memory) (qb b a t W q v j : ℕ) : Prop where
  source : m coeffQuotient = (qb:ℤ)
  current : m coeffCurrent = (b:ℤ)
  next : m coeffNext = (a:ℤ)
  left : m coeffCursor = (j:ℤ)
  width : m span = (W:ℤ)
  bits : ∀ i<t, m (qb+i)=(((q/2^i)%2:ℕ):ℤ)
  baseBits : ∀ i<W, m (b+i)=0 ∨ m (b+i)=1
  baseValue : wordValue m b W = (v:ℤ)
  accBits : ∀ i<W, m (a+i)=0 ∨ m (a+i)=1
  accValue : wordValue m a W = (((q/2^j)*v:ℕ):ℤ)

structure CoeffReplayGeometry (qb b a t W B : ℕ) : Prop where
  qBig : 259 ≤ qb
  curBig : 259 ≤ b
  accBig : 259 ≤ a
  qRoom : qb+t ≤ B
  curRoom : b+W ≤ B
  accRoom : a+W ≤ B
  qSeparate : qb+t ≤ a ∨ a+W ≤ qb
  curSeparate : b+W ≤ a ∨ a+W ≤ b

theorem bounded_tick {P s t B} (tick : step P s=some t)
    (sBound : StoreBound B s.memory) (tBound : StoreBound B t.memory) :
    BoundedPath P s t 1 B := by
  refine ⟨1,le_rfl,tick,?_⟩
  intro e et v run
  have possibilities : e=0 ∨ e=1 := by omega
  rcases possibilities with rfl|rfl
  · have eq := Option.some.inj run
    subst v
    exact sBound
  · change step P s=some v at run
    have eq := Option.some.inj (run.symm.trans tick)
    subst v
    exact tBound

theorem bound_at_end {P s t B c} (run : BoundedPath P s t c B) : StoreBound B t.memory := by
  obtain ⟨fuel,_,path,safe⟩ := run
  exact safe _ le_rfl _ path

private theorem outside_same {m n : Memory} {b W : ℕ}
    (h : ∀ i<W, n (b+i)=m (b+i)) : wordValue n b W=wordValue m b W := by
  induction W with
  | zero => rfl
  | succ W ih => rw [wordValue,wordValue,h W (by omega),ih (fun i hi => h i (by omega))]

private theorem getD_before {α : Type} (l r : List α) (i : ℕ) (d : α) (h : i<l.length) :
    (l++r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem getD_after {α : Type} (l r : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    (l++r).getD i d = r.getD (i-l.length) d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right h]

private theorem columnComponents {P : ANTLocal.IntRAM.Program} {pc : ℕ}
    (loc : Occurs P pc coefficientColumn) :
    Occurs P (pc+3) (shiftOne coeffNext (imm 0)) ∧
      Occurs P (pc+14) (combine false coeffNext coeffCurrent coeffNext) := by
  have code : deterministicCode (coefficientColumn.emit pc) =
    coeffColumnPrelude ++
      (deterministicCode ((shiftOne coeffNext (imm 0)).emit (pc+3)) ++
        [.branch .eq (.direct outerBit) (.constant 0) (pc+31)]) ++
        deterministicCode ((combine false coeffNext coeffCurrent coeffNext).emit (pc+14)) := by
    simp only [coefficientColumn,deterministicCode,List.map_append,List.map_map]
    rfl
  constructor
  · intro i
    have e := loc ⟨3+i.val,by change 3+i.val<31; have : i.val<10 := i.isLt;omega⟩
    change P.getD (pc+(3+i.val)) .halt =
      (deterministicCode (coefficientColumn.emit pc)).getD (3+i.val) .halt at e
    have i10 : i.val<10 := i.isLt
    rw [code,List.append_assoc,getD_after _ _ _ _ (by change 3 ≤ 3+i.val;omega),
      show coeffColumnPrelude.length=3 by rfl,Nat.add_sub_cancel_left,
      getD_before _ _ _ _ (by change i.val<11;omega),
      getD_before _ _ _ _ (by change i.val<10;omega)] at e
    simpa only [Nat.add_assoc] using e
  · intro i
    have e := loc ⟨14+i.val,by change 14+i.val<31;have : i.val<17 := i.isLt;omega⟩
    change P.getD (pc+(14+i.val)) .halt =
      (deterministicCode (coefficientColumn.emit pc)).getD (14+i.val) .halt at e
    rw [code,getD_after _ _ _ _ (by change 14 ≤ 14+i.val;omega),
      show (coeffColumnPrelude ++
      (deterministicCode ((shiftOne coeffNext (imm 0)).emit (pc+3)) ++
        [Instruction.branch .eq (.direct outerBit) (.constant 0) (pc+31)])).length=14 by rfl,
      Nat.add_sub_cancel_left] at e
    simpa only [Nat.add_assoc] using e

set_option maxHeartbeats 2000000 in
-- Follow every step through a real digit shift and optional coefficient add.
theorem coefficientColumn_run (P : ANTLocal.IntRAM.Program) (pc qb b a t W q v j B : ℕ) (m : Memory)
    (loc : Occurs P pc coefficientColumn) (geom : CoeffReplayGeometry qb b a t W B)
    (ready : CoeffReplayReady m qb b a t W q v (j+1))
    (active : j<t) (fits : q*v<2^W) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+31,out⟩ (10+23*W) B ∧
      CoeffReplayReady out qb b a t W q v j ∧ CoeffFrame m out a W := by
  obtain ⟨locShift,locAdd⟩ := columnComponents loc
  have aBig := geom.accBig
  have bBig := geom.curBig
  have qBig := geom.qBig
  have qRoom := geom.qRoom
  let z := (q/2^j)%2
  let s0 := Function.update m coeffCursor (j:ℤ)
  let s1 := Function.update s0 ptr ((qb+j:ℕ):ℤ)
  let s2 := Function.update s1 outerBit (z:ℤ)
  have f0 : P.getD pc .halt = .arithmetic .sub (.direct coeffCursor) (.constant 1) (.direct coeffCursor) :=
    loc ⟨0,by change 0<31;decide⟩
  have f1 : P.getD (pc+1) .halt = .arithmetic .add (.direct coeffQuotient) (.direct coeffCursor) (.direct ptr) :=
    loc ⟨1,by change 1<31;decide⟩
  have f2 : P.getD (pc+2) .halt = .arithmetic .add (.indirect ptr) (.constant 0) (.direct outerBit) :=
    loc ⟨2,by change 2<31;decide⟩
  have f13 : P.getD (pc+13) .halt = .branch .eq (.direct outerBit) (.constant 0) (pc+31) :=
    loc ⟨13,by change 13<31;decide⟩
  have zBit : z=0 ∨ z=1 := by have p : z<2 := Nat.mod_lt _ (by decide);omega
  have cap0 : StoreBound B s0 := boundedUpdate safe (by rw [Int.natAbs_natCast];omega)
  have cap1 : StoreBound B s1 := boundedUpdate cap0 (by rw [Int.natAbs_natCast];omega)
  have cap2 : StoreBound B s2 := boundedUpdate cap1 (by rw [Int.natAbs_natCast];omega)
  have r0 : step P ⟨pc,m⟩=some ⟨pc+1,s0⟩ := by
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s0,ready.left]
  have r1 : step P ⟨pc+1,s0⟩=some ⟨pc+2,s1⟩ := by
    rw [step,f1]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s0,s1,coeffQuotient,coeffCursor,ready.source]
  have r2 : step P ⟨pc+2,s1⟩=some ⟨pc+3,s2⟩ := by
    have ptrValue : s1 ptr=((qb+j:ℕ):ℤ) := by simp [s1]
    have field : s1 (qb+j) = (z:ℤ) := by
      simp only [s1,s0,Function.update_of_ne (show qb+j ≠ ptr by change qb+j ≠ 19;omega),
        Function.update_of_ne (show qb+j ≠ coeffCursor by change qb+j ≠ 75;omega)]
      exact ready.bits j active
    have readBit : ANTLocal.IntRAM.read s1 (Operand.indirect ptr)=some (z:ℤ) := by
      rw [ANTLocal.IntRAM.read,ptrValue,if_pos (Int.natCast_nonneg _),
        show ((qb+j:ℕ):ℤ).toNat=qb+j by omega,field]
    rw [step,f2]
    simp only [readBit]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s2]
  have prePath := boundedPath_trans (boundedPath_trans (bounded_tick r0 safe cap0)
    (bounded_tick r1 cap0 cap1)) (bounded_tick r2 cap1 cap2)
  have preFrame (i : ℕ) (low : 32 ≤ i) (exclude : i ≠ coeffCursor) : s2 i=m i := by
    simp only [s2,s1,s0,Function.update_of_ne exclude,
      Function.update_of_ne (show i ≠ ptr by change i ≠ 19;omega),
      Function.update_of_ne (show i ≠ outerBit by change i ≠ 23;omega)]
  have spanOK : s2 span=(W:ℤ) := by simp [s2,s1,s0,span,ptr,outerBit,coeffCursor,ready.width]
  have accPtr : s2 coeffNext=(a:ℤ) := (preFrame _ (by decide) (by decide)).trans ready.next
  obtain ⟨shifted,shPath,shFrame,shiftDigits⟩ := coefficientShift_run P (pc+3) coeffNext a W B s2
    locShift (by decide) (by change 93<a;omega) (by omega) accPtr spanOK geom.accRoom cap2
  have keepShift (i : ℕ) (high : 32 ≤ i) (outside : i<a ∨ a+W ≤ i) : shifted i=s2 i := by
    exact shFrame i (by change i ≠ 19;omega) (by change i ≠ 15;omega)
      (by change i ≠ 13;omega) (by change i ≠ 18;omega) outside
  have coeffIn (i : ℕ) (iw : i<W) : s2 (a+i)=0 ∨ s2 (a+i)=1 := by
    rw [preFrame _ (by omega) (by change a+i ≠ 75;omega)]
    exact ready.accBits i iw
  have oldVal : wordValue s2 a W = (((q/2^(j+1))*v:ℕ):ℤ) :=
    (outside_same (fun i _ => preFrame (a+i) (by omega) (by change a+i ≠ 75;omega))).trans ready.accValue
  let old := (q/2^(j+1))*v
  let new := (q/2^j)*v
  have double : 2*old+z*v=new := by
    dsimp [old,new,z]
    conv_rhs => rw [AdaptiveDivision.nextPrefix q j]
    ring
  have boundNew : new<2^W := (Nat.mul_le_mul_right v (Nat.div_le_self _ _)).trans_lt fits
  have doubleFits : 2*wordValue s2 a W < (2:ℤ)^W := by
    rw [oldVal]
    have h : 2*old<2^W := by omega
    exact_mod_cast h
  have shValue := shiftedWord_exact coeffIn shiftDigits doubleFits
  have outBits (i : ℕ) (iw : i<W) : shifted (a+i)=0 ∨ shifted (a+i)=1 := by
    rw [shiftDigits i iw]
    by_cases hz : i=0
    · simp [hz]
    · simp only [hz,if_false]
      exact coeffIn _ (by omega)
  have shCap := bound_at_end shPath
  have digit : shifted outerBit=(z:ℤ) := by
    have eq : shifted outerBit=s2 outerBit := shFrame _ (by decide) (by decide) (by decide) (by decide)
      (.inl (by change 23<a;omega))
    rw [eq]
    simp [s2]
  have shWidth : shifted span=(W:ℤ) :=
    (shFrame _ (by decide) (by decide) (by decide) (by decide) (.inl (by change 5<a;omega))).trans spanOK
  have finishCommon (out : Memory) (outSpan : out span=(W:ℤ))
      (frame : ∀ i, 32 ≤ i → (i<a ∨ a+W ≤ i) → out i=s2 i)
      (valBits : ∀ i<W, out (a+i)=0 ∨ out (a+i)=1)
      (valAcc : wordValue out a W = (new:ℤ)) :
      CoeffReplayReady out qb b a t W q v j ∧ CoeffFrame m out a W := by
    have frameAll (i : ℕ) (hi : 32 ≤ i) (off : i ≠ coeffCursor)
        (apart : i<a ∨ a+W ≤ i) : out i=m i := (frame i hi apart).trans (preFrame i hi off)
    have frameB (i : ℕ) (iw : i<W) : out (b+i)=m (b+i) := by
      apply frameAll _ (by omega) (by change b+i ≠ 75;omega)
      rcases geom.curSeparate with h|h
      · exact .inl (by omega)
      · exact .inr (by omega)
    have frameQ (i : ℕ) (iw : i<t) : out (qb+i)=m (qb+i) := by
      apply frameAll _ (by omega) (by change qb+i ≠ 75;omega)
      rcases geom.qSeparate with h|h
      · exact .inl (by omega)
      · exact .inr (by omega)
    refine ⟨⟨?_,?_,?_,?_,outSpan,?_,?_,(outside_same frameB).trans ready.baseValue,valBits,valAcc⟩,frameAll⟩
    · exact (frameAll _ (by decide) (by decide) (.inl (by change 73<a;omega))).trans ready.source
    · exact (frameAll _ (by decide) (by decide) (.inl (by change 92<a;omega))).trans ready.current
    · exact (frameAll _ (by decide) (by decide) (.inl (by change 93<a;omega))).trans ready.next
    · rw [frame _ (by decide) (.inl (by change 75<a;omega))]
      simp [s2,s1,s0,outerBit,ptr,coeffCursor]
    · intro i hi
      exact (frameQ i hi).trans (ready.bits i hi)
    · intro i hi
      rw [frameB i hi]
      exact ready.baseBits i hi
  have middle := boundedPath_trans prePath shPath
  rcases zBit with z0|z1
  · have branch : step P ⟨pc+3+10,shifted⟩=some ⟨pc+31,shifted⟩ := by
      rw [step,show pc+3+10=pc+13 by omega,f13]
      simp [ANTLocal.IntRAM.read,comparison,digit,z0]
    have exactV : wordValue shifted a W=(new:ℤ) := by
      rw [shValue,oldVal]
      have h : (2:ℕ)*old=new := by simpa [z0] using double
      exact_mod_cast h
    obtain ⟨data,frame⟩ := finishCommon shifted shWidth keepShift outBits exactV
    exact ⟨shifted,boundedPath_mono (boundedPath_trans middle (unchangedStep branch shCap)) (by omega),data,frame⟩
  · have branch : step P ⟨pc+3+10,shifted⟩=some ⟨pc+14,shifted⟩ := by
      rw [step,show pc+3+10=pc+13 by omega,f13]
      simp [ANTLocal.IntRAM.read,comparison,digit,z1]
    have shAcc : shifted coeffNext=(a:ℤ) :=
      (keepShift _ (by decide) (.inl (by change 93<a;omega))).trans accPtr
    have shCurrent : shifted coeffCurrent=(b:ℤ) :=
      (keepShift _ (by decide) (.inl (by change 92<a;omega))).trans
      ((preFrame _ (by decide) (by decide)).trans ready.current)
    have preservedB (i : ℕ) (hi : i<W) : shifted (b+i)=m (b+i) := by
      apply Eq.trans (keepShift _ (by omega) _) (preFrame _ (by omega) (by change b+i ≠ 75;omega))
      rcases geom.curSeparate with h|h
      · exact .inl (by omega)
      · exact .inr (by omega)
    have currentBits (i : ℕ) (hi : i<W) : shifted (b+i)=0 ∨ shifted (b+i)=1 := by
      rw [preservedB i hi]
      exact ready.baseBits i hi
    have bc : compatibleWords b a W := by
      rcases geom.curSeparate with h|h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨k,out,_,clock,run,carryBit,finalBits,frame,_,_,safeRun,equation⟩ :=
      TwoSquaresMachine.SetupWords.combine_run_with_last false P (pc+14) coeffNext coeffCurrent coeffNext a b a W shifted
        locAdd (by decide) (by decide) (by decide) (by change 93<a;omega)
        (by change 92<a;omega) (by change 93<a;omega) (by omega) (by omega)
        shAcc shCurrent shAcc shWidth (.inl rfl) bc outBits currentBits
    have addPath : BoundedPath P ⟨pc+14,shifted⟩ ⟨pc+31,out⟩ (3+15*W) B :=
      ⟨k,clock,by simpa only [Nat.add_assoc] using run,
        safeRun B shCap geom.accRoom geom.curRoom geom.accRoom⟩
    have currentValue := (outside_same preservedB).trans ready.baseValue
    have eq' : wordValue out a W+2^W*out carry=(new:ℤ) := by
      have valEq : 2*wordValue s2 a W+wordValue shifted b W=(new:ℤ) := by
        rw [oldVal,currentValue]
        have h : (2:ℕ)*old+v=new := by simpa [z1] using double
        exact_mod_cast h
      simpa only [Bool.false_eq_true,if_false,shValue,valEq] using equation
    have vOut : wordValue out a W=(new:ℤ) := by
      have eq : wordValue out a W + 2^W*out carry = (new:ℤ)+0 := by simpa only [add_zero] using eq'
      have inside : (new:ℤ)+0<2^W := by exact_mod_cast (show new+0<2^W by simpa using boundNew)
      simpa only [add_zero] using addedWord_exact finalBits carryBit eq inside
    have nextSpan : out span=(W:ℤ) := (frame _ (by simp [combineWorkRegister,lane,ptr,xDigit,yDigit,value,carry,span]) (.inl (by change 5<a;omega))).trans shWidth
    have keep (i : ℕ) (hi : 32 ≤ i) (off : i<a ∨ a+W ≤ i) : out i=s2 i := by
      have mask : ¬combineWorkRegister i := by
        simp [combineWorkRegister, lane, ptr, xDigit, yDigit, value, carry]
        omega
      exact (frame i mask off).trans (keepShift i hi off)
    obtain ⟨done,same⟩ := finishCommon out nextSpan keep finalBits vOut
    have connected := boundedPath_trans (boundedPath_trans middle (unchangedStep branch shCap)) addPath
    exact ⟨out,boundedPath_mono connected (by omega),done,same⟩

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision.StoreSafety

private theorem loopBody {P : Program} {pc : ℕ} (loc : Occurs P pc coefficientLoop) :
    Occurs P (pc+1) coefficientColumn := by
  intro i
  have hi : i.val < 31 := i.isLt
  have e := loc ⟨1+i.val,by change 1+i.val<33;omega⟩
  change P.getD (pc+(1+i.val)) .halt =
    (deterministicCode (coefficientLoop.emit pc)).getD (1+i.val) .halt at e
  have tape : deterministicCode (coefficientLoop.emit pc) =
    (.branch .eq (.direct coeffCursor) (.constant 0) (pc+33)) ::
      (deterministicCode (coefficientColumn.emit (pc+1)) ++
        [.branch .eq (.constant 0) (.constant 0) pc]) := by
    simp [coefficientLoop,loopUntil,deterministicCode,List.map_append,jump,coefficientColumn]
  rw [tape,Nat.add_comm 1 i.val] at e
  change P.getD (pc+(i.val+1)) .halt =
    (deterministicCode (coefficientColumn.emit (pc+1)) ++
      [Instruction.branch .eq (.constant 0) (.constant 0) pc]).getD i.val .halt at e
  have small : i.val < (deterministicCode (coefficientColumn.emit (pc+1))).length := by
    rw [show (deterministicCode (coefficientColumn.emit (pc+1))).length=31 by rfl]
    exact hi
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left small,Nat.add_comm i.val 1,Nat.add_assoc] using e

set_option maxHeartbeats 1100000 in
-- Each cycle reads one recorded bit and reuses the same two work banks.
theorem coefficientLoop_run (P : Program) (pc qb b a t W q v j B : ℕ) (m : Memory)
    (loc : Occurs P pc coefficientLoop) (geom : CoeffReplayGeometry qb b a t W B)
    (ready : CoeffReplayReady m qb b a t W q v j) (active : j ≤ t)
    (fits : q*v<2^W) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+33,out⟩ (1+j*(12+23*W)) B ∧
      CoeffReplayReady out qb b a t W q v 0 ∧ CoeffFrame m out a W := by
  have body := loopBody loc
  have start : P.getD pc .halt = .branch .eq (.direct coeffCursor) (.constant 0) (pc+33) :=
    loc ⟨0,by change 0<33;decide⟩
  have back : P.getD (pc+32) .halt = .branch .eq (.constant 0) (.constant 0) pc :=
    loc ⟨32,by change 32<33;decide⟩
  induction j generalizing m with
  | zero =>
    have endStep : step P ⟨pc,m⟩=some ⟨pc+33,m⟩ := by
      rw [step,start]
      simp [ANTLocal.IntRAM.read,comparison,ready.left]
    exact ⟨m,by simpa only [Nat.zero_mul,Nat.add_zero] using unchangedStep endStep safe,ready,
      fun _ _ _ _ => rfl⟩
  | succ j ih =>
    have enter : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
      rw [step,start]
      simp [ANTLocal.IntRAM.read,comparison,ready.left]
      omega
    obtain ⟨mid,ran,next,frame⟩ := coefficientColumn_run P (pc+1) qb b a t W q v j B m
      body geom ready (by omega) fits safe
    have midSafe := bound_at_end ran
    have ret : step P ⟨pc+1+31,mid⟩=some ⟨pc,mid⟩ := by
      rw [step,show pc+1+31=pc+32 by omega,back]
      simp [ANTLocal.IntRAM.read,comparison]
    obtain ⟨out,later,result,thenFrame⟩ := ih mid next (by omega) midSafe
    have cycle := boundedPath_trans (boundedPath_trans (unchangedStep enter safe) ran)
      (unchangedStep ret midSafe)
    refine ⟨out,boundedPath_mono (boundedPath_trans cycle later) ?_,result,?_⟩
    · have per : (j+1)*(12+23*W)=j*(12+23*W)+(12+23*W) := by ring
      rw [per]
      omega
    · intro i hi hs hr
      exact (thenFrame _ hi hs hr).trans (frame _ hi hs hr)

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision.StoreSafety

abbrev clearAlias := 43
abbrev clearSaved := 95

def rotateInstructions : Program :=
  [.arithmetic .add (.direct coeffPrevious) (.constant 0) (.direct coeffSaved),
   .arithmetic .add (.direct coeffCurrent) (.constant 0) (.direct coeffPrevious),
   .arithmetic .add (.direct coeffNext) (.constant 0) (.direct coeffCurrent),
   .arithmetic .add (.direct coeffSaved) (.constant 0) (.direct coeffNext),
   .arithmetic .sub (.constant 1) (.direct coeffSign) (.direct coeffSign)]

def coefficientRotate : Block := ⟨5,fun _ => rotateInstructions.map Instr.deterministic⟩

def coefficientClear : Block :=
  blocks [put clearSaved (reg clearAlias),put clearAlias (reg coeffNext),
    clearWord clearAlias,put clearAlias (reg clearSaved)]

theorem directCopyBounded {P : Program} {pc src dst B : ℕ} {m : Memory}
    (inst : P.getD pc .halt = .arithmetic .add (.direct src) (.constant 0) (.direct dst))
    (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m dst (m src)⟩ 1 B := by
  apply bounded_tick _ safe (boundedUpdate safe (safe src))
  rw [step,inst]
  simp [ANTLocal.IntRAM.read,arithmetic,address]

/-- Rotate the old previous, old current, and work-buffer pointers in
constant time, preserving all cells outside the five written registers. -/
theorem coefficientRotate_run (P : Program) (pc B : ℕ) (m : Memory) (negative : Bool)
    (loc : Occurs P pc coefficientRotate) (cap : StoreBound B m) (room : 1 ≤ B)
    (sign : m coeffSign=(if negative then 1 else 0)) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+5,out⟩ 5 B ∧
      out coeffPrevious=m coeffCurrent ∧ out coeffCurrent=m coeffNext ∧
      out coeffNext=m coeffPrevious ∧ out coeffSign=(if !negative then 1 else 0) ∧
      ∀ i, i ≠ coeffPrevious → i ≠ coeffCurrent → i ≠ coeffNext → i ≠ coeffSign →
        i ≠ coeffSaved → out i=m i := by
  let u := Function.update m coeffSaved (m coeffPrevious)
  let v := Function.update u coeffPrevious (m coeffCurrent)
  let w := Function.update v coeffCurrent (m coeffNext)
  let x := Function.update w coeffNext (m coeffPrevious)
  let out := Function.update x coeffSign (if !negative then 1 else 0)
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct coeffPrevious) (.constant 0) (.direct coeffSaved) :=
    loc ⟨0,by change 0<5;decide⟩
  have f1 : P.getD (pc+1) .halt =
      .arithmetic .add (.direct coeffCurrent) (.constant 0) (.direct coeffPrevious) :=
    loc ⟨1,by change 1<5;decide⟩
  have f2 : P.getD (pc+2) .halt =
      .arithmetic .add (.direct coeffNext) (.constant 0) (.direct coeffCurrent) :=
    loc ⟨2,by change 2<5;decide⟩
  have f3 : P.getD (pc+3) .halt =
      .arithmetic .add (.direct coeffSaved) (.constant 0) (.direct coeffNext) :=
    loc ⟨3,by change 3<5;decide⟩
  have f4 : P.getD (pc+4) .halt =
      .arithmetic .sub (.constant 1) (.direct coeffSign) (.direct coeffSign) :=
    loc ⟨4,by change 4<5;decide⟩
  have r0 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B := directCopyBounded f0 cap
  have r1 : BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,v⟩ 1 B := by
    have h : u coeffCurrent=m coeffCurrent := by simp [u,coeffCurrent,coeffSaved]
    simpa only [h] using directCopyBounded f1 (bound_at_end r0)
  have r2 : BoundedPath P ⟨pc+2,v⟩ ⟨pc+3,w⟩ 1 B := by
    have h : v coeffNext=m coeffNext := by simp [v,u,coeffNext,coeffPrevious,coeffSaved]
    simpa only [h] using directCopyBounded f2 (bound_at_end r1)
  have r3 : BoundedPath P ⟨pc+3,w⟩ ⟨pc+4,x⟩ 1 B := by
    have h : w coeffSaved=m coeffPrevious := by simp [w,v,u,coeffSaved,coeffCurrent,coeffPrevious]
    simpa only [h] using directCopyBounded f3 (bound_at_end r2)
  have low : (if !negative then (1:ℤ) else 0).natAbs ≤ B := by cases negative <;> simpa using room
  have endCap : StoreBound B out := boundedUpdate (bound_at_end r3) low
  have r4 : BoundedPath P ⟨pc+4,x⟩ ⟨pc+5,out⟩ 1 B := by
    apply bounded_tick _ (bound_at_end r3) endCap
    have h : x coeffSign = (if negative then (1:ℤ) else 0) := by
      simp [x,w,v,u,coeffSign,coeffNext,coeffCurrent,coeffPrevious,coeffSaved,sign]
    rw [step,f4]
    cases negative <;> simp [ANTLocal.IntRAM.read,address,arithmetic,h,out]
  refine ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans r0 r1) r2) r3) r4,
    ?_,?_,?_,by simp [out],?_⟩
  · simp [out,x,w,v,coeffSign,coeffNext,coeffCurrent,coeffPrevious]
  · simp [out,x,w,coeffSign,coeffNext,coeffCurrent]
  · simp [out,x,coeffSign,coeffNext]
  · intro i ip ic inx isig isaved
    simp only [out,x,w,v,u,Function.update_of_ne ip,Function.update_of_ne ic,Function.update_of_ne inx,
      Function.update_of_ne isig,Function.update_of_ne isaved]

private theorem clear_getD_before {A : Type} (l r : List A) (i : ℕ) (d : A) (h : i<l.length) :
    (l++r).getD i d=l.getD i d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
private theorem clear_getD_after {A : Type} (l r : List A) (i : ℕ) (d : A) (h : l.length ≤ i) :
    (l++r).getD i d=r.getD (i-l.length) d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right h]

private theorem coefficientClear_sub {P : Program} {pc : ℕ} (placed : Occurs P pc coefficientClear) :
    Occurs P (pc+2) (clearWord clearAlias) := by
  intro i
  have j : i.val<6 := i.isLt
  have fetched := placed ⟨2+i.val,by change 2+i.val<9;omega⟩
  change P.getD (pc+(2+i.val)) .halt =
    (deterministicCode (coefficientClear.emit pc)).getD (2+i.val) .halt at fetched
  have layout : deterministicCode (coefficientClear.emit pc) =
      [.arithmetic .add (.direct clearAlias) (.constant 0) (.direct clearSaved),
       .arithmetic .add (.direct coeffNext) (.constant 0) (.direct clearAlias)] ++
      (deterministicCode ((clearWord clearAlias).emit (pc+2)) ++
       [.arithmetic .add (.direct clearSaved) (.constant 0) (.direct clearAlias)]) := by
    simp only [coefficientClear,blocks,List.foldr_cons,List.foldr_nil,seq,empty,deterministicCode,
      List.map_append,List.append_nil]
    rfl
  rw [layout,clear_getD_after _ _ _ _ (by simp),show
      ([.arithmetic .add (.direct clearAlias) (.constant 0) (.direct clearSaved),
        .arithmetic .add (.direct coeffNext) (.constant 0) (.direct clearAlias)] : Program).length=2 by rfl,
      Nat.add_sub_cancel_left,clear_getD_before _ _ _ _ (by change i.val<6;exact j)] at fetched
  simpa only [Nat.add_assoc] using fetched

/-- Clear the scratch coefficient array using a temporary alias to the
existing certified zeroing block. The original alias value is restored. -/
theorem coefficientClear_run (P : Program) (pc a W B : ℕ) (m : Memory)
    (loc : Occurs P pc coefficientClear) (large : 259 ≤ a)
    (room : a+W ≤ B) (ptrEq : m coeffNext=(a:ℤ)) (width : m span=(W:ℤ))
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+9,out⟩ (5+5*W) B ∧
      (∀ i<W, out (a+i)=0) ∧ (∀ k, 32 ≤ k → k ≠ clearSaved → (k<a ∨ a+W ≤ k) → out k=m k) := by
  let s := Function.update m clearSaved (m clearAlias)
  let t := Function.update s clearAlias (a:ℤ)
  have f0 : P.getD pc .halt = .arithmetic .add (.direct clearAlias) (.constant 0) (.direct clearSaved) :=
    loc ⟨0,by change 0<9;decide⟩
  have f1 : P.getD (pc+1) .halt = .arithmetic .add (.direct coeffNext) (.constant 0) (.direct clearAlias) :=
    loc ⟨1,by change 1<9;decide⟩
  have f8 : P.getD (pc+8) .halt = .arithmetic .add (.direct clearSaved) (.constant 0) (.direct clearAlias) :=
    loc ⟨8,by change 8<9;decide⟩
  have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B := directCopyBounded f0 safe
  have second : BoundedPath P ⟨pc+1,s⟩ ⟨pc+2,t⟩ 1 B := by
    have h : s coeffNext=(a:ℤ) := by simp [s,coeffNext,clearSaved,ptrEq]
    simpa only [h] using directCopyBounded f1 (bound_at_end first)
  have sWidth : t span=(W:ℤ) := by simp [t,s,span,clearSaved,clearAlias,width]
  have sBase : t clearAlias=(a:ℤ) := by simp [t]
  obtain ⟨mid,ran,_,_,_,zero,_,allSafe,frame⟩ :=
    TwoSquaresMachine.SetupWords.clear_word_with_bound P (pc+2) W a clearAlias t (by decide)
      (by omega) sWidth sBase (coefficientClear_sub loc)
  have body : BoundedPath P ⟨pc+2,t⟩ ⟨pc+8,mid⟩ (5*W+2) B :=
    ⟨5*W+2,le_rfl,by simpa only [Nat.add_assoc] using ran,allSafe B (bound_at_end second) room⟩
  let out := Function.update mid clearAlias (m clearAlias)
  have saved : mid clearSaved=m clearAlias := by
    have same := frame clearSaved (by decide) (by decide) (.inl (by change 95<a;omega))
    rw [same]
    simp [t,s,clearAlias,clearSaved]
  have tail : BoundedPath P ⟨pc+8,mid⟩ ⟨pc+9,out⟩ 1 B := by
    simpa only [saved] using directCopyBounded f8 (bound_at_end body)
  have all := boundedPath_trans (boundedPath_trans (boundedPath_trans first second) body) tail
  refine ⟨out,boundedPath_mono all (by omega),?_,?_⟩
  · intro i hi
    rw [show out (a+i)=mid (a+i) from Function.update_of_ne (by change a+i ≠ 43;omega) ..]
    exact zero i hi
  · intro i hi off outside
    by_cases same : i=clearAlias
    · subst i
      simp [out]
    · have keep : mid i=t i := frame _ (by change i ≠ 13;omega) (by change i ≠ 19;omega) outside
      simp only [out,t,s,Function.update_of_ne same,Function.update_of_ne off,keep]

end ANT.Ch4.InverseMachine
end


@[expose] public section

namespace ANT.Ch4.InverseMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision.StoreSafety

structure CoefficientState (m : Memory) (p b a W u v : ℕ) (negative : Bool) : Prop where
  previous : m coeffPrevious = (p:ℤ)
  current : m coeffCurrent = (b:ℤ)
  next : m coeffNext = (a:ℤ)
  width : m coeffWidth = (W:ℤ)
  sign : m coeffSign = (if negative then 1 else 0)
  previousBits : ∀ i<W, m (p+i)=0 ∨ m (p+i)=1
  previousValue : wordValue m p W = (u:ℤ)
  currentBits : ∀ i<W, m (b+i)=0 ∨ m (b+i)=1
  currentValue : wordValue m b W = (v:ℤ)
  zeroNext : ∀ i<W, m (a+i)=0

structure AfterGeometry (qb p b a t W B : ℕ) : Prop extends CoeffReplayGeometry qb b a t W B where
  prevBig : 259 ≤ p
  prevRoom : p+W ≤ B
  prevNext : p+W ≤ a ∨ a+W ≤ p
  prevCurr : p+W ≤ b ∨ b+W ≤ p

/-- The actual high-bank coefficient arithmetic following one Euclidean
division. The quotient tape is already recorded in little-endian order. -/
def afterCoefficientRound : Block :=
  blocks [put span (reg coeffWidth),put coeffCursor (reg coeffCount),coefficientLoop,
    combine false coeffNext coeffPrevious coeffNext,coefficientRotate,coefficientClear]

structure AfterLocations (P : Program) (pc : ℕ) : Prop where
  spanWrite : P.getD pc .halt = .arithmetic .add (reg coeffWidth) (imm 0) (.direct span)
  cursorWrite : P.getD (pc+1) .halt = .arithmetic .add (reg coeffCount) (imm 0) (.direct coeffCursor)
  replay : Occurs P (pc+2) coefficientLoop
  addPrev : Occurs P (pc+35) (combine false coeffNext coeffPrevious coeffNext)
  rotate : Occurs P (pc+52) coefficientRotate
  clear : Occurs P (pc+57) coefficientClear

private theorem gD_before {α : Type} (l r : List α) (i : ℕ) (d : α) (h : i<l.length) :
    (l++r).getD i d=l.getD i d := by simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
private theorem gD_after {α : Type} (l r : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    (l++r).getD i d=r.getD (i-l.length) d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right h]

private theorem seqLeft {P : Program} {pc : ℕ} {a b : Block}
    (h : Occurs P pc (seq a b)) (len : (deterministicCode (a.emit pc)).length = a.length) :
    Occurs P pc a := by
  intro i
  have e := h ⟨i.val,by change i.val < a.length + b.length;have := i.isLt;omega⟩
  change P.getD (pc+i.val) .halt = (deterministicCode ((seq a b).emit pc)).getD i.val .halt at e
  rw [show deterministicCode ((seq a b).emit pc) =
      deterministicCode (a.emit pc) ++ deterministicCode (b.emit (pc+a.length)) by
       simp [seq,deterministicCode,List.map_append],gD_before _ _ _ _ (by rw [len];exact i.isLt)] at e
  exact e

private theorem seqRight {P : Program} {pc : ℕ} {a b : Block}
    (h : Occurs P pc (seq a b)) (len : (deterministicCode (a.emit pc)).length = a.length) :
    Occurs P (pc+a.length) b := by
  intro i
  have e := h ⟨a.length+i.val,by change a.length+i.val < a.length+b.length;have := i.isLt;omega⟩
  change P.getD (pc+(a.length+i.val)) .halt =
    (deterministicCode ((seq a b).emit pc)).getD (a.length+i.val) .halt at e
  rw [show deterministicCode ((seq a b).emit pc) =
      deterministicCode (a.emit pc) ++ deterministicCode (b.emit (pc+a.length)) by
       simp [seq,deterministicCode,List.map_append],gD_after _ _ _ _ (by rw [len];omega),
       len,Nat.add_sub_cancel_left] at e
  simpa only [Nat.add_assoc] using e

set_option maxHeartbeats 1600000 in
-- Pin all five relocated subblocks to their physical offsets.
theorem afterLocations {P : Program} {pc : ℕ} (loc : Occurs P pc afterCoefficientRound) :
    AfterLocations P pc := by
  change Occurs P pc (seq (put span (reg coeffWidth)) (seq (put coeffCursor (reg coeffCount))
    (seq coefficientLoop (seq (combine false coeffNext coeffPrevious coeffNext)
      (seq coefficientRotate (seq coefficientClear TwoSquaresMachine.Assembly.empty)))))) at loc
  have second := seqRight loc rfl
  have replay := seqRight second rfl
  have addPrev := seqRight replay rfl
  have rotate := seqRight addPrev rfl
  have clear := seqRight rotate rfl
  have f0 : P.getD (pc+0) .halt = .arithmetic .add (reg coeffWidth) (imm 0) (.direct span) :=
    (seqLeft loc rfl) ⟨0,by decide⟩
  have f1 : P.getD (pc+1+0) .halt = .arithmetic .add (reg coeffCount) (imm 0) (.direct coeffCursor) :=
    (seqLeft second rfl) ⟨0,by decide⟩
  have f2 : Occurs P (pc+1+1) coefficientLoop := seqLeft replay rfl
  have f35 : Occurs P (pc+1+1+33) (combine false coeffNext coeffPrevious coeffNext) := seqLeft addPrev rfl
  have f52 : Occurs P (pc+1+1+33+17) coefficientRotate := seqLeft rotate rfl
  have f57 : Occurs P (pc+1+1+33+17+5) coefficientClear := seqLeft clear rfl
  exact ⟨by simpa only [Nat.add_zero] using f0,by simpa only [Nat.add_zero] using f1,
    f2,f35,f52,f57⟩

private theorem coeffValueCongr {m n : Memory} {a W : ℕ}
    (h : ∀ i<W, n (a+i)=m (a+i)) : wordValue n a W=wordValue m a W := by
  induction W with
  | zero => rfl
  | succ W ih => rw [wordValue,wordValue,h W (by omega),ih (fun i hi => h i (by omega))]

private theorem all_zero_word (m : Memory) (a W : ℕ) (z : ∀ i<W, m (a+i)=0) :
    wordValue m a W=0 := by
  induction W with
  | zero => rfl
  | succ W ih => rw [wordValue,z W (by omega),mul_zero,add_zero,ih (fun i hi => z i (by omega))]

def AfterFrame (m out : Memory) (p a W : ℕ) : Prop :=
  ∀ i, 32 ≤ i → i ≠ coeffPrevious → i ≠ coeffCurrent → i ≠ coeffNext → i ≠ coeffSign →
    i ≠ coeffCursor → i ≠ coeffSaved → i ≠ clearSaved →
    (i<p ∨ p+W ≤ i) → (i<a ∨ a+W ≤ i) → out i=m i

set_option maxHeartbeats 2800000 in
-- The coefficient product and previous magnitude are connected to one
-- contiguous tape before the registers rotate and the unused bank clears.
theorem afterCoefficientRound_run (P : Program) (pc qb p b a W t q u v B : ℕ)
    (negative : Bool) (m : Memory) (loc : Occurs P pc afterCoefficientRound)
    (geom : AfterGeometry qb p b a t W B)
    (state : CoefficientState m p b a W u v negative)
    (qBase : m coeffQuotient=(qb:ℤ)) (count : m coeffCount=(t:ℤ))
    (bits : ∀ i<t, m (qb+i)=(((q/2^i)%2:ℕ):ℤ))
    (fitQuotient : q<2^t) (fitSum : u+q*v<2^W) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+66,out⟩ (16+20*W+t*(12+23*W)) B ∧
      CoefficientState out b a p W v (u+q*v) (!negative) ∧ AfterFrame m out p a W := by
  have sites := afterLocations loc
  have pBig := geom.prevBig
  have bBig := geom.curBig
  have aBig := geom.accBig
  have qBig := geom.qBig
  let s := Function.update m span (W:ℤ)
  let r := Function.update s coeffCursor (t:ℤ)
  have loadSpan : BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B := by
    simpa only [state.width] using directCopyBounded sites.spanWrite safe
  have loadCursor : BoundedPath P ⟨pc+1,s⟩ ⟨pc+2,r⟩ 1 B := by
    have h : s coeffCount=(t:ℤ) := by simp [s,coeffCount,span,count]
    simpa only [h] using directCopyBounded sites.cursorWrite (bound_at_end loadSpan)
  have initFrame (i : ℕ) (hi : 32 ≤ i) (off : i ≠ coeffCursor) : r i=m i := by
    simp only [r,s,Function.update_of_ne off,
      Function.update_of_ne (show i ≠ span by change i ≠ 5;omega)]
  have initWord : wordValue r a W=0 := by
    apply all_zero_word
    intro i hi
    rw [initFrame _ (by omega) (by change a+i ≠ 75;omega)]
    exact state.zeroNext i hi
  have init : CoeffReplayReady r qb b a t W q v t := by
    refine ⟨?_,?_,?_,by simp [r],by simp [r,s,coeffCursor,span],?_,?_,?_,?_,?_⟩
    · exact (initFrame _ (by decide) (by decide)).trans qBase
    · exact (initFrame _ (by decide) (by decide)).trans state.current
    · exact (initFrame _ (by decide) (by decide)).trans state.next
    · intro i hi
      rw [initFrame _ (by omega) (by change qb+i ≠ 75;omega)]
      exact bits i hi
    · intro i hi
      rw [initFrame _ (by omega) (by change b+i ≠ 75;omega)]
      exact state.currentBits i hi
    · exact (coeffValueCongr (fun i _ => initFrame _ (by omega) (by change b+i ≠ 75;omega))).trans state.currentValue
    · intro i hi
      rw [initFrame _ (by omega) (by change a+i ≠ 75;omega),state.zeroNext i hi]
      simp
    · rw [Nat.div_eq_of_lt fitQuotient]
      simpa using initWord
  have fitProduct : q*v<2^W := by omega
  obtain ⟨acc,replayed,ready,recordFrame⟩ :=
    coefficientLoop_run P (pc+2) qb b a t W q v t B r sites.replay geom.toCoeffReplayGeometry init
      le_rfl fitProduct (bound_at_end loadCursor)
  have runFrame (i : ℕ) (hi : 32 ≤ i) (off : i ≠ coeffCursor) (outside : i<a ∨ a+W ≤ i) : acc i=m i :=
    (recordFrame i hi off outside).trans (initFrame i hi off)
  have previousFrame (i : ℕ) (hi : i<W) : acc (p+i)=m (p+i) := by
    apply runFrame _ (by omega) (by change p+i ≠ 75;omega)
    rcases geom.prevNext with hb|ha
    · exact .inl (by omega)
    · exact .inr (by omega)
  have previousBits (i : ℕ) (hi : i<W) : acc (p+i)=0 ∨ acc (p+i)=1 := by
    rw [previousFrame i hi]
    exact state.previousBits i hi
  have previousValue := (coeffValueCongr previousFrame).trans state.previousValue
  have accP : acc coeffPrevious=(p:ℤ) :=
    (runFrame _ (by decide) (by decide) (.inl (by change 69<a;omega))).trans state.previous
  have compatible : compatibleWords p a W := by
    rcases geom.prevNext with h|h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  obtain ⟨ticks,sum,_,time,execution,carryBit,sumBits,sumFrame,_,_,sumSafe,sumEq⟩ :=
    TwoSquaresMachine.SetupWords.combine_run_with_last false P (pc+35) coeffNext coeffPrevious coeffNext a p a W acc sites.addPrev
      (by decide) (by decide) (by decide) (by change 93<a;omega) (by change 69<a;omega)
      (by change 93<a;omega) (by omega) (by omega) ready.next accP ready.next ready.width
      (.inl rfl) compatible ready.accBits previousBits
  have sumPath : BoundedPath P ⟨pc+35,acc⟩ ⟨pc+52,sum⟩ (3+15*W) B :=
    ⟨ticks,time,by simpa only [Nat.add_assoc] using execution,
      sumSafe B (bound_at_end replayed) geom.accRoom geom.prevRoom geom.accRoom⟩
  have sumValue : wordValue sum a W=((u+q*v:ℕ):ℤ) := by
    have expression : wordValue sum a W+(2:ℤ)^W*sum carry=((q*v:ℕ):ℤ)+(u:ℤ) := by
      simpa only [Bool.false_eq_true,if_false,ready.accValue,pow_zero,Nat.div_one,previousValue] using sumEq
    have hh : ((q*v:ℕ):ℤ)+(u:ℤ)<2^W := by
      exact_mod_cast (show q*v+u<2^W by simpa only [Nat.add_comm] using fitSum)
    have v0 := addedWord_exact sumBits carryBit expression hh
    rw [v0, Nat.cast_add,add_comm]
  have higher (i : ℕ) (hi : 32 ≤ i) (outside : i<a ∨ a+W ≤ i) : sum i=acc i := by
    have h : ¬combineWorkRegister i := by
      simp [combineWorkRegister,lane,ptr,xDigit,yDigit,value,carry]
      omega
    exact sumFrame i h outside
  have sumSign : sum coeffSign=(if negative then 1 else 0) :=
    (higher _ (by decide) (.inl (by change 70<a;omega))).trans
    ((runFrame _ (by decide) (by decide) (.inl (by change 70<a;omega))).trans state.sign)
  have sumSpan : sum span=(W:ℤ) := (sumFrame _ (by simp [combineWorkRegister,lane,ptr,xDigit,yDigit,value,carry,span]) (.inl (by change 5<a;omega))).trans ready.width
  obtain ⟨rot,rotated,newP,newB,newA,newS,same⟩ :=
    coefficientRotate_run P (pc+52) B sum negative sites.rotate (bound_at_end sumPath) (by have room := geom.accRoom;omega) sumSign
  have rotSpan : rot span=(W:ℤ) := (same _ (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans sumSpan
  have rotNext : rot coeffNext=(p:ℤ) :=
    newA.trans ((higher _ (by decide) (.inl (by change 69<a;omega))).trans accP)
  obtain ⟨out,cleared,zeros,clearFrame⟩ := coefficientClear_run P (pc+57) p W B rot sites.clear pBig
    geom.prevRoom rotNext rotSpan (bound_at_end rotated)
  have outP : out coeffPrevious=(b:ℤ) :=
    (clearFrame _ (by decide) (by decide) (.inl (by change 69<p;omega))).trans
      (newP.trans ((higher _ (by decide) (.inl (by change 92<a;omega))).trans ready.current))
  have outB : out coeffCurrent=(a:ℤ) :=
    (clearFrame _ (by decide) (by decide) (.inl (by change 92<p;omega))).trans
      (newB.trans ((higher _ (by decide) (.inl (by change 93<a;omega))).trans ready.next))
  have outA : out coeffNext=(p:ℤ) :=
    (clearFrame _ (by decide) (by decide) (.inl (by change 93<p;omega))).trans rotNext
  have outW : out coeffWidth=(W:ℤ) :=
    (clearFrame _ (by decide) (by decide) (.inl (by change 82<p;omega))).trans
      ((same _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((higher _ (by decide) (.inl (by change 82<a;omega))).trans
          ((runFrame _ (by decide) (by decide) (.inl (by change 82<a;omega))).trans state.width)))
  have outS := (clearFrame coeffSign (by decide) (by decide) (.inl (by change 70<p;omega))).trans newS
  have afterFrame : AfterFrame m out p a W := by
    intro i hi ip ic inn is sg saved temp lo up
    exact (clearFrame i hi temp lo).trans ((same i ip ic inn is saved).trans
      ((higher i hi up).trans (runFrame i hi sg up)))
  have unchangedWord (i : ℕ) (hi : i<W) : out (b+i)=m (b+i) := by
    apply afterFrame _ (by omega) (by change b+i ≠ 69;omega) (by change b+i ≠ 92;omega)
      (by change b+i ≠ 93;omega) (by change b+i ≠ 70;omega) (by change b+i ≠ 75;omega)
      (by change b+i ≠ 94;omega) (by change b+i ≠ 95;omega)
    · rcases geom.prevCurr with h|h
      · exact .inr (by omega)
      · exact .inl (by omega)
    · rcases geom.curSeparate with h|h
      · exact .inl (by omega)
      · exact .inr (by omega)
  have writtenWord (i : ℕ) (hi : i<W) : out (a+i)=sum (a+i) := by
    apply Eq.trans (clearFrame _ (by omega) (by change a+i ≠ 95;omega) _) _
    · rcases geom.prevNext with h|h
      · exact .inr (by omega)
      · exact .inl (by omega)
    · apply same
      all_goals first
        | change a+i ≠ 69;omega
        | change a+i ≠ 92;omega
        | change a+i ≠ 93;omega
        | change a+i ≠ 70;omega
        | change a+i ≠ 94;omega
  have start := boundedPath_trans (boundedPath_trans loadSpan loadCursor) replayed
  have path := boundedPath_trans (boundedPath_trans (boundedPath_trans start sumPath) rotated) cleared
  refine ⟨out,boundedPath_mono path (by omega),⟨outP,outB,outA,outW,outS,?_,?_,?_,?_,zeros⟩,afterFrame⟩
  · intro i hi; rw [unchangedWord i hi]; exact state.currentBits i hi
  · exact (coeffValueCongr unchangedWord).trans state.currentValue
  · intro i hi; rw [writtenWord i hi]; exact sumBits i hi
  · exact (coeffValueCongr writtenWord).trans sumValue


/-- The coefficient phase preserves the binary scratch window used by the
next restoring remainder round. -/
theorem afterFrame_heap {m out : Memory} {p b a W u v stop : ℕ} {negative : Bool}
    (initial : BinaryHeap stop m)
    (state : CoefficientState out b a p W u v negative)
    (frame : AfterFrame m out p a W) : BinaryHeap stop out := by
  intro i low top
  by_cases scratch : p ≤ i ∧ i<p+W
  · have index : i-p<W := by omega
    have zero := state.zeroNext (i-p) index
    rw [show p+(i-p)=i by omega] at zero
    rw [zero]
    decide
  · by_cases target : a ≤ i ∧ i<a+W
    · have index : i-a<W := by omega
      have bits := state.currentBits (i-a) index
      rw [show a+(i-a)=i by omega] at bits
      obtain hz|ho := bits
      · rw [hz];decide
      · rw [ho];decide
    · rw [frame i (by omega) (by change i ≠ 69;omega) (by change i ≠ 92;omega)
          (by change i ≠ 93;omega) (by change i ≠ 70;omega) (by change i ≠ 75;omega)
          (by change i ≠ 94;omega) (by change i ≠ 95;omega) (by omega) (by omega)]
      exact initial i low top


/-- Transport live coefficient data through a phase that preserves its five
descriptor cells and the three reserved array ranges. -/
theorem CoefficientState.transport {m out : Memory} {p b a W u v : ℕ} {negative : Bool}
    (state : CoefficientState m p b a W u v negative)
    (controls : ∀ i ∈ [coeffPrevious,coeffCurrent,coeffNext,coeffWidth,coeffSign], out i=m i)
    (old : ∀ i<W, out (p+i)=m (p+i))
    (current : ∀ i<W, out (b+i)=m (b+i))
    (scratch : ∀ i<W, out (a+i)=m (a+i)) :
    CoefficientState out p b a W u v negative := by
  refine ⟨(controls _ (by simp)).trans state.previous,
    (controls _ (by simp)).trans state.current,
    (controls _ (by simp)).trans state.next,
    (controls _ (by simp)).trans state.width,
    (controls _ (by simp)).trans state.sign,?_,?_,?_,?_,?_⟩
  · intro i hi;rw [old i hi];exact state.previousBits i hi
  · exact (coeffValueCongr old).trans state.previousValue
  · intro i hi;rw [current i hi];exact state.currentBits i hi
  · exact (coeffValueCongr current).trans state.currentValue
  · intro i hi;rw [scratch i hi];exact state.zeroNext i hi

theorem CoefficientState.transportHigh {m out : Memory} {p b a W u v : ℕ} {negative : Bool}
    (state : CoefficientState m p b a W u v negative)
    (pHi : 64 ≤ p) (bHi : 64 ≤ b) (aHi : 64 ≤ a)
    (frame : ∀ i, 64 ≤ i → out i=m i) : CoefficientState out p b a W u v negative := by
  apply state.transport
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact frame _ (by decide)
  · intro i _;exact frame _ (by omega)
  · intro i _;exact frame _ (by omega)
  · intro i _;exact frame _ (by omega)

end ANT.Ch4.InverseMachine
end

@[expose] public section
namespace ANT.Ch4.InverseReadout

open ANTLocal.IntRAM AdaptiveDivision
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

set_option maxHeartbeats 1000000 in
-- Count each real test and each real cursor advance before using its index.
theorem trimBlock_bounded (P : Program) (pc a w x B : ℕ) (m : Memory)
    (loc : Occurs P pc trimBlock) (large : 64 ≤ a)
    (base : m scanRemainder = (a : ℤ)) (spanOK : m scanWidth = (w : ℤ))
    (value : wordValue m a w = (x : ℤ))
    (binary : ∀ i < w, m (a + i) = 0 ∨ m (a + i) = 1)
    (safe : BoundedMemory m B) (room : a+w ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 7,out⟩ (2 + 6 * w) B ∧
      out trimmedWidth = (x.size : ℤ) ∧ ∀ i, i ≠ ptr → i ≠ trimmedWidth → out i = m i := by
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct scanWidth) (.constant 0) (.direct trimmedWidth) :=
    loc ⟨0, by change 0 < 7; decide⟩
  have f1 : P.getD (pc + 1) .halt = .branch .eq (.direct trimmedWidth) (.constant 0) (pc + 7) :=
    loc ⟨1, by change 1 < 7; decide⟩
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct scanRemainder) (.direct trimmedWidth) (.direct ptr) :=
    loc ⟨2, by change 2 < 7; decide⟩
  have f3 : P.getD (pc + 3) .halt = .arithmetic .sub (.direct ptr) (.constant 1) (.direct ptr) :=
    loc ⟨3, by change 3 < 7; decide⟩
  have f4 : P.getD (pc + 4) .halt = .branch .ne (.indirect ptr) (.constant 0) (pc + 7) :=
    loc ⟨4, by change 4 < 7; decide⟩
  have f5 : P.getD (pc + 5) .halt =
      .arithmetic .sub (.direct trimmedWidth) (.constant 1) (.direct trimmedWidth) :=
    loc ⟨5, by change 5 < 7; decide⟩
  have f6 : P.getD (pc + 6) .halt = .branch .eq (.constant 0) (.constant 0) (pc + 1) :=
    loc ⟨6, by change 6 < 7; decide⟩
  let hit (u v : Memory) : Prop := ∀ i, i ≠ ptr → i ≠ trimmedWidth → v i = u i
  have lo (i : ℕ) : a + i ≠ ptr := by change a + i ≠ 19; omega
  have hi (i : ℕ) : a + i ≠ trimmedWidth := by change a + i ≠ 39; omega
  have tighten (j : ℕ) (valid : j ≤ w) (u : Memory)
      (width : u trimmedWidth = (j : ℤ)) (uFrame : hit m u)
      (zeros : ∀ i < w, j ≤ i → m (a + i) = 0) (su : BoundedMemory u B) :
      ∃ out, BoundedPath P ⟨pc + 1,u⟩ ⟨pc + 7,out⟩ (1 + 6 * j) B ∧
        out trimmedWidth = (x.size : ℤ) ∧ hit m out := by
    induction j generalizing u with
    | zero =>
      have exit : step P ⟨pc + 1,u⟩ = some ⟨pc + 7,u⟩ := by
        rw [step,f1]
        simp [ANTLocal.IntRAM.read, comparison, width]
      have len := trimWidth_correct m a w 0 x valid value binary zeros (.inl rfl)
      refine ⟨u,by simpa only [Nat.zero_mul, Nat.add_zero] using BoundedPath.single (path1 exit) su su,?_,uFrame⟩
      simpa only [← len] using width
    | succ j ih =>
      have start : Path P ⟨pc + 1,u⟩ ⟨pc + 2,u⟩ 1 := by
        apply path1
        rw [step,f1]
        simp [ANTLocal.IntRAM.read, comparison, width]
        omega
      let v := Function.update u ptr ((a + j + 1 : ℕ) : ℤ)
      let z := Function.update v ptr ((a + j : ℕ) : ℤ)
      have getAddr : Path P ⟨pc + 2,u⟩ ⟨pc + 3,v⟩ 1 := by
        have base' : u scanRemainder = (a : ℤ) :=
          (uFrame _ (by decide) (by decide)).trans base
        apply path1
        rw [step,f2]
        simp [ANTLocal.IntRAM.read, address, arithmetic, width, base', v, add_assoc]
      have predAddr : Path P ⟨pc + 3,v⟩ ⟨pc + 4,z⟩ 1 := by
        apply path1
        rw [step,f3]
        simp [ANTLocal.IntRAM.read, address, arithmetic, z, v]
      have zFrame : hit m z := by
        intro i away one
        simpa only [z, v, Function.update_of_ne away] using uFrame i away one
      have payload : ANTLocal.IntRAM.read z (.indirect ptr) = some (m (a + j)) := by
        have addr : z ptr = ((a + j:ℕ):ℤ) := by simp [z]
        have index : ((a + j:ℕ):ℤ).toNat = a + j := by omega
        rw [ANTLocal.IntRAM.read, addr, if_pos (Int.natCast_nonneg _), index,
          zFrame _ (lo j) (hi j)]
      have sv : BoundedMemory v B := su.write (by simp; omega)
      have sz : BoundedMemory z B := sv.write (by simp; omega)
      have before := ((BoundedPath.single start su su).trans
        (BoundedPath.single getAddr su sv)).trans (BoundedPath.single predAddr sv sz)
      by_cases hz : m (a + j) = 0
      · have check : Path P ⟨pc + 4,z⟩ ⟨pc + 5,z⟩ 1 := by
          apply path1
          rw [step,f4]
          simp only [payload]
          simp [comparison, ANTLocal.IntRAM.read, hz]
        let q := Function.update z trimmedWidth (j : ℤ)
        have move : Path P ⟨pc + 5,z⟩ ⟨pc + 6,q⟩ 1 := by
          have zLen : z trimmedWidth = ((j + 1:ℕ):ℤ) := by simp [z,v,ptr,trimmedWidth,width]
          apply path1
          rw [step,f5]
          simp [ANTLocal.IntRAM.read, address, arithmetic, zLen, q]
        have loop : Path P ⟨pc + 6,q⟩ ⟨pc + 1,q⟩ 1 := by
          apply path1
          rw [step,f6]
          simp [ANTLocal.IntRAM.read, comparison]
        have qFrame : hit m q := by
          intro i off c
          simpa only [q, Function.update_of_ne c] using zFrame i off c
        have zeroNext (i : ℕ) (iw : i < w) (ji : j ≤ i) : m (a + i) = 0 := by
          by_cases eq : i = j
          · simpa [eq] using hz
          · exact zeros i iw (by omega)
        have sq : BoundedMemory q B := sz.write (by simp; omega)
        obtain ⟨out, leave, len, off⟩ := ih (by omega) q (by simp [q]) qFrame zeroNext sq
        have ready := (((before.trans (BoundedPath.single check sz sz)).trans
          (BoundedPath.single move sz sq)).trans (BoundedPath.single loop sq sq)).trans leave
        exact ⟨out,ready.widen (by omega),len,off⟩
      · have check : Path P ⟨pc + 4,z⟩ ⟨pc + 7,z⟩ 1 := by
          apply path1
          rw [step,f4]
          simp only [payload]
          simp [comparison, ANTLocal.IntRAM.read, hz]
        have last : m (a + j) = 1 := (binary j (by omega)).resolve_left hz
        have len := trimWidth_correct m a w (j + 1) x valid value binary zeros
          (.inr (by simpa only [Nat.add_one_sub_one] using last))
        refine ⟨z,(before.trans (BoundedPath.single check sz sz)).widen (by omega),?_,zFrame⟩
        have measured : z trimmedWidth = ((j + 1:ℕ):ℤ) := by
          simp [z,v,ptr,trimmedWidth,width]
        exact measured.trans (congrArg (fun n : ℕ => (n : ℤ)) len)
  let st := Function.update m trimmedWidth (w : ℤ)
  have init : Path P ⟨pc,m⟩ ⟨pc + 1,st⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,spanOK,st]
  have initial : hit m st := by
    intro i _ ne
    simp only [st, Function.update_of_ne ne]
  obtain ⟨out,done,len,frame⟩ := tighten w le_rfl st (by simp [st]) initial
    (fun i hi ge => (False.elim (by omega))) (safe.write (by simp; omega))
  exact ⟨out,((BoundedPath.single init safe (safe.write (by simp;omega))).trans done).widen (by omega),
    len,frame⟩

end ANT.Ch4.InverseReadout
end

@[expose] public section
namespace ANT.Ch4.InverseReadout

open ANTLocal.IntRAM AdaptiveDivision
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

abbrev invModulusPtr := 68
abbrev invMagnitudePtr := 69
abbrev invSign := 70
abbrev invSuccess := 71
abbrev invScratchPtr := 72

def inverseSerializeInstructions (pc : ℕ) : Program :=
  [.arithmetic .add (.direct scanRemainder) (.constant 0) (.direct 0),
   .arithmetic .add (.constant 6) (.constant 0) (.direct 1),
   .arithmetic .add (.direct trimmedWidth) (.constant 0) (.direct 2),
   .branch .ne (.direct 2) (.constant 0) (pc + 5),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
   .arithmetic .add (.direct 0) (.direct 2) (.direct 2)] ++
    outputCopyInstructions (pc + 6) ++
  [.arithmetic .sub (.direct 1) (.constant 6) (.direct 5),
   .arithmetic .add (.constant 2) (.constant 0) (.direct 0),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 1),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 3),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 4)]

def inverseSerializeBlock : Block :=
  ⟨17, fun pc => (inverseSerializeInstructions pc).map Instr.deterministic⟩

private theorem setSmall {P : Program} {pc index : ℕ} {m : Memory} {value : ℤ}
    (h : P.getD pc .halt=.arithmetic .add (.constant value) (.constant 0) (.direct index)) :
    Path P ⟨pc,m⟩ ⟨pc+1,Function.update m index value⟩ 1 := by
  apply path1
  rw [step,h]
  simp [ANTLocal.IntRAM.read,address,arithmetic]

set_option maxHeartbeats 1000000 in
-- Copy the canonical coefficient word past the flag and the two integer headers.
theorem inverseSerialize_run (P : Program) (pc a x B : ℕ) (m : Memory)
    (located : Occurs P pc inverseSerializeBlock) (above : 64 ≤ a)
    (src : m scanRemainder=(a:ℤ)) (width : m trimmedWidth=(x.size:ℤ))
    (bits : ∀ i < bitLength (x:ℤ), m (a+i)=(((x/2^i)%2:ℕ):ℤ))
    (safe : BoundedMemory m B) (room : a+bitLength (x:ℤ) ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+17,out⟩ (13+5*bitLength (x:ℤ)) B ∧
      outputMatches out [(1:ℤ),(x:ℤ)] := by
  let n := bitLength (x:ℤ)
  have nd : (binaryDigits x).length=n := by simp [n,binaryDigits_width,bitLength]
  let s := Function.update m 0 (a:ℤ)
  let t := Function.update s 1 6
  let u := Function.update t 2 (x.size:ℤ)
  let v := Function.update t 2 (n:ℤ)
  let q := Function.update v 2 ((a+n:ℕ):ℤ)
  have fetch (i : ℕ) (hi : i<17) : P.getD (pc+i) .halt=(inverseSerializeInstructions pc).getD i .halt := by
    simpa [inverseSerializeBlock,deterministicCode,List.map_map,Function.comp_def] using located ⟨i,hi⟩
  have r0 : Path P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 := by
    apply path1
    have op : P.getD pc .halt=.arithmetic .add (.direct scanRemainder) (.constant 0) (.direct 0) :=
      fetch 0 (by decide)
    rw [step,op]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s,src]
  have r1 : Path P ⟨pc+1,s⟩ ⟨pc+2,t⟩ 1 := setSmall (fetch 1 (by decide))
  have r2 : Path P ⟨pc+2,t⟩ ⟨pc+3,u⟩ 1 := by
    apply path1
    have op : P.getD (pc+2) .halt=.arithmetic .add (.direct trimmedWidth) (.constant 0) (.direct 2) :=
      fetch 2 (by decide)
    rw [step,op]
    simp [ANTLocal.IntRAM.read,address,arithmetic,u,t,s,trimmedWidth,width]
  have sc : BoundedMemory s B := safe.write (by simp; omega)
  have tc : BoundedMemory t B := sc.write (by norm_num; omega)
  have uc : BoundedMemory u B := tc.write (by rw [←width]; exact safe _)
  have vc : BoundedMemory v B := tc.write (by simp; omega)
  have qc : BoundedMemory q B := vc.write (by simp; omega)
  have branch : BoundedPath P ⟨pc+3,u⟩ ⟨pc+5,v⟩ 2 B := by
    have op : P.getD (pc+3) .halt=.branch .ne (.direct 2) (.constant 0) (pc+5) :=
      fetch 3 (by decide)
    by_cases zero : x.size=0
    · have one : n=1 := by simp [n,bitLength,zero]
      have first : Path P ⟨pc+3,u⟩ ⟨pc+4,u⟩ 1 := by
        apply path1
        rw [step,op]
        simp [ANTLocal.IntRAM.read,comparison,u,zero]
      have second : Path P ⟨pc+4,u⟩ ⟨pc+5,v⟩ 1 := by
        apply path1
        have op : P.getD (pc+4) .halt=.arithmetic .add (.constant 1) (.constant 0) (.direct 2) :=
          fetch 4 (by decide)
        rw [step,op]
        simp [ANTLocal.IntRAM.read,address,arithmetic,u,v,one]
      exact (BoundedPath.single first uc uc).trans (BoundedPath.single second uc vc)
    · have eq : n=x.size := by
        simp only [n,bitLength,Int.natAbs_natCast]
        exact max_eq_right (Nat.pos_of_ne_zero zero)
      have first : Path P ⟨pc+3,u⟩ ⟨pc+5,v⟩ 1 := by
        apply path1
        rw [step,op]
        simp [ANTLocal.IntRAM.read,comparison,u,v,eq,zero]
      exact (BoundedPath.single first uc vc).widen (by decide)
  have r5 : Path P ⟨pc+5,v⟩ ⟨pc+6,q⟩ 1 := by
    apply path1
    have op : P.getD (pc+5) .halt=.arithmetic .add (.direct 0) (.direct 2) (.direct 2) :=
      fetch 5 (by decide)
    rw [step,op]
    simp [ANTLocal.IntRAM.read,address,arithmetic,q,v,t,s]
  have copyFetch (i : ℕ) (hi : i<5) : P.getD (pc+6+i) .halt=(outputCopyInstructions (pc+6)).getD i .halt := by
    have h := fetch (6+i) (by omega)
    rw [Nat.add_assoc]
    exact h.trans (by interval_cases i <;> rfl)
  have word (i : ℕ) (hi : i<n) : q (a+i)=((binaryDigits x).getD i 0:ℤ) := by
    rw [binaryDigits_at]
    have keeper : q (a+i)=m (a+i) := by
      simp only [q,v,t,s,Function.update_of_ne (by omega:a+i≠0),
        Function.update_of_ne (by omega:a+i≠1),Function.update_of_ne (by omega:a+i≠2)]
    exact keeper.trans (bits i hi)
  obtain ⟨copied,copy,finalPtr,fields,_⟩ :=
    traceCopy_run P (pc+6) a 6 n (fun i => ((binaryDigits x).getD i 0:ℤ)) q
      copyFetch (by omega) (by decide) (.inl (by omega))
      (by simp [q,v,t,s]) (by simp [q,v,t]) (by simp [q]) word B qc (by omega) (by omega)
  let a5 := Function.update copied 5 (n:ℤ)
  let a0 := Function.update a5 0 2
  let a1 := Function.update a0 1 0
  let a2 := Function.update a1 2 1
  let a3 := Function.update a2 3 1
  let out := Function.update a3 4 0
  have w5 : Path P ⟨pc+11,copied⟩ ⟨pc+12,a5⟩ 1 := by
    apply path1
    have op : P.getD (pc+11) .halt=.arithmetic .sub (.direct 1) (.constant 6) (.direct 5) :=
      fetch 11 (by decide)
    rw [step,op]
    simp [ANTLocal.IntRAM.read,address,arithmetic,finalPtr,a5]
  have w0 : Path P ⟨pc+12,a5⟩ ⟨pc+13,a0⟩ 1 := setSmall (fetch 12 (by decide))
  have w1 : Path P ⟨pc+13,a0⟩ ⟨pc+14,a1⟩ 1 := setSmall (fetch 13 (by decide))
  have w2 : Path P ⟨pc+14,a1⟩ ⟨pc+15,a2⟩ 1 := setSmall (fetch 14 (by decide))
  have w3 : Path P ⟨pc+15,a2⟩ ⟨pc+16,a3⟩ 1 := setSmall (fetch 15 (by decide))
  have w4 : Path P ⟨pc+16,a3⟩ ⟨pc+17,out⟩ 1 := setSmall (fetch 16 (by decide))
  have s5 : BoundedMemory a5 B := copy.output.write (by simp; omega)
  have s0 : BoundedMemory a0 B := s5.write (by norm_num; omega)
  have s1 : BoundedMemory a1 B := s0.write (by simp)
  have s2 : BoundedMemory a2 B := s1.write (by norm_num; omega)
  have s3 : BoundedMemory a3 B := s2.write (by norm_num; omega)
  have so : BoundedMemory out B := s3.write (by simp)
  have before := (((BoundedPath.single r0 safe sc).trans (BoundedPath.single r1 sc tc)).trans
    (BoundedPath.single r2 tc uc)).trans (branch.trans (BoundedPath.single r5 vc qc))
  have mid : BoundedPath P ⟨pc+6,q⟩ ⟨pc+11,copied⟩ (1+5*n) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using copy
  have last := (((((BoundedPath.single w5 copy.output s5).trans (BoundedPath.single w0 s5 s0)).trans
    (BoundedPath.single w1 s0 s1)).trans (BoundedPath.single w2 s1 s2)).trans
    (BoundedPath.single w3 s2 s3)).trans (BoundedPath.single w4 s3 so)
  refine ⟨out,((before.trans mid).trans last).widen (by omega),?_⟩
  have one : serializeInteger (1:ℤ)=[0,1,1] := by decide
  have tail : serializeInteger (x:ℤ)=[0,(n:ℤ)]++(binaryDigits x).map Int.ofNat := by
    simp [serializeInteger,nd]
  have formula : serialize [(1:ℤ),(x:ℤ)]=[2,0,1,1,0,(n:ℤ)]++(binaryDigits x).map Int.ofNat := by
    simp [serialize,one,tail]
  intro j hj
  rw [formula] at hj ⊢
  by_cases small : j<6
  · interval_cases j <;> simp [out,a3,a2,a1,a0,a5]
  · have nLength : ([2,0,1,1,0,(n:ℤ)]++(binaryDigits x).map Int.ofNat : List ℤ).length=6+n := by
      simp [nd]
      omega
    rw [nLength] at hj
    have hi : j-6<n := by omega
    have actual := fields _ hi
    rw [show 6+(j-6)=j by omega] at actual
    have same : out j=copied j := by
      simp only [out,a3,a2,a1,a0,a5,Function.update_of_ne (by omega:j≠4),
        Function.update_of_ne (by omega:j≠3),Function.update_of_ne (by omega:j≠2),
        Function.update_of_ne (by omega:j≠1),Function.update_of_ne (by omega:j≠0),
        Function.update_of_ne (by omega:j≠5)]
    rw [same,actual]
    conv_rhs => rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp;omega)]
    change _ = ((binaryDigits x).map Int.ofNat)[j-6]?.getD 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem (by simpa [nd] using hi : j-6<(binaryDigits x).length),Option.map_some,Option.getD_some]
    rfl

end ANT.Ch4.InverseReadout
end

@[expose] public section
namespace ANT.Ch4.InverseReadout

open ANTLocal.IntRAM AdaptiveDivision
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def inverseEntryInstructions (pc : ℕ) : Program :=
  [.branch .eq (.direct invSuccess) (.constant 0) (pc+48),
   .arithmetic .add (.direct span) (.constant 0) (.direct scanWidth),
   .branch .eq (.direct invSign) (.constant 0) (pc+22)]

def inverseMiddleInstructions (pc : ℕ) : Program :=
  [.arithmetic .add (.direct invScratchPtr) (.constant 0) (.direct scanRemainder),
   .branch .eq (.constant 0) (.constant 0) (pc+3),
   .arithmetic .add (.direct invMagnitudePtr) (.constant 0) (.direct scanRemainder)]

def inverseEndInstructions (pc : ℕ) : Program :=
  [.branch .eq (.constant 0) (.constant 0) (pc+5),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 0),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 1),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 3)]

def inverseEntryBlock : Block :=
  ⟨3, fun pc => (inverseEntryInstructions pc).map Instr.deterministic⟩
def inverseMiddleBlock : Block :=
  ⟨3, fun pc => (inverseMiddleInstructions pc).map Instr.deterministic⟩
def inverseEndBlock : Block :=
  ⟨5, fun pc => (inverseEndInstructions pc).map Instr.deterministic⟩

def inverseReadoutBlock : Block :=
  ⟨52, fun pc => inverseEntryBlock.emit pc ++
    (combine true invModulusPtr invMagnitudePtr invScratchPtr).emit (pc+3) ++
    inverseMiddleBlock.emit (pc+20) ++ trimBlock.emit (pc+23) ++
    inverseSerializeBlock.emit (pc+30) ++ inverseEndBlock.emit (pc+47)⟩

structure InverseReadoutPlacement (P : Program) (pc : ℕ) : Prop where
  entry : Occurs P pc inverseEntryBlock
  subtract : Occurs P (pc+3) (combine true invModulusPtr invMagnitudePtr invScratchPtr)
  select : Occurs P (pc+20) inverseMiddleBlock
  trim : Occurs P (pc+23) trimBlock
  write : Occurs P (pc+30) inverseSerializeBlock
  exit : Occurs P (pc+47) inverseEndBlock

private theorem readoutSlice {P : Program} {pc off : ℕ} {outer inside : Block}
    (here : Occurs P pc outer) (pre post : Program) (width : pre.length=off)
    (layout : deterministicCode (outer.emit pc) =
      pre ++ deterministicCode (inside.emit (pc+off)) ++ post)
    (actual : (deterministicCode (inside.emit (pc+off))).length=inside.length)
    (range : off+inside.length ≤ outer.length) : Occurs P (pc+off) inside := by
  intro i
  have idx : off+i.val<outer.length := by have z := i.isLt; omega
  have h := here ⟨off+i.val,idx⟩
  change P.getD (pc+(off+i.val)) .halt=(deterministicCode (outer.emit pc)).getD (off+i.val) .halt at h
  conv_rhs at h =>
    rw [layout,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      width,Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [actual]; exact i.isLt),
      ← List.getD_eq_getElem?_getD]
  simpa only [Nat.add_assoc] using h

set_option maxHeartbeats 1000000 in
-- Use the measured block lengths to identify every relocated path and guard.
theorem inverseReadout_placement {P : Program} {pc : ℕ}
    (loc : Occurs P pc inverseReadoutBlock) : InverseReadoutPlacement P pc := by
  let a := deterministicCode (inverseEntryBlock.emit pc)
  let b := deterministicCode ((combine true invModulusPtr invMagnitudePtr invScratchPtr).emit (pc+3))
  let c := deterministicCode (inverseMiddleBlock.emit (pc+20))
  let d := deterministicCode (trimBlock.emit (pc+23))
  let e := deterministicCode (inverseSerializeBlock.emit (pc+30))
  let f := deterministicCode (inverseEndBlock.emit (pc+47))
  have full : deterministicCode (inverseReadoutBlock.emit pc) = a++b++c++d++e++f := by
    simp only [inverseReadoutBlock,deterministicCode,List.map_append]
    rfl
  have al : a.length=3 := rfl
  have bl : b.length=17 := rfl
  have cl : c.length=3 := rfl
  have dl : d.length=7 := rfl
  have el : e.length=17 := rfl
  have fl : f.length=5 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact readoutSlice (off:=0) (inside:=inverseEntryBlock) loc [] (b++c++d++e++f) rfl
      (by rw [full]; simp only [a,Nat.add_zero,List.nil_append,List.append_assoc]) al (by decide)
  · exact readoutSlice (off:=3) (inside:=combine true invModulusPtr invMagnitudePtr invScratchPtr)
      loc a (c++d++e++f) al (by rw [full]; simp only [b,List.append_assoc]) bl (by decide)
  · exact readoutSlice (off:=20) (inside:=inverseMiddleBlock) loc (a++b) (d++e++f)
      (by simp only [List.length_append,al,bl])
      (by rw [full]; simp only [c,List.append_assoc]) cl (by decide)
  · exact readoutSlice (off:=23) (inside:=trimBlock) loc (a++b++c) (e++f)
      (by simp only [List.length_append,al,bl,cl])
      (by rw [full]; simp only [d,List.append_assoc]) dl (by decide)
  · exact readoutSlice (off:=30) (inside:=inverseSerializeBlock) loc (a++b++c++d) f
      (by simp only [List.length_append,al,bl,cl,dl])
      (by rw [full]) el (by decide)
  · exact readoutSlice (off:=47) (inside:=inverseEndBlock) loc (a++b++c++d++e) []
      (by simp only [List.length_append,al,bl,cl,dl,el])
      (by rw [full,List.append_nil]) fl (by decide)

private theorem directStep {P : Program} {pc src dst : ℕ} {m : Memory} {v : ℤ}
    (op : P.getD pc .halt=.arithmetic .add (.direct src) (.constant 0) (.direct dst))
    (value : m src=v) : Path P ⟨pc,m⟩ ⟨pc+1,Function.update m dst v⟩ 1 := by
  apply path1
  rw [step,op]
  simp [ANTLocal.IntRAM.read,address,arithmetic,value]

private theorem constStep {P : Program} {pc dst : ℕ} {m : Memory} {v : ℤ}
    (op : P.getD pc .halt=.arithmetic .add (.constant v) (.constant 0) (.direct dst)) :
    Path P ⟨pc,m⟩ ⟨pc+1,Function.update m dst v⟩ 1 := by
  apply path1
  rw [step,op]
  simp [ANTLocal.IntRAM.read,address,arithmetic]

private theorem jumpStep {P : Program} {pc entry : ℕ} {m : Memory}
    (op : P.getD pc .halt=.branch .eq (.constant 0) (.constant 0) entry) :
    Path P ⟨pc,m⟩ ⟨entry,m⟩ 1 := by
  apply path1
  rw [step,op]
  simp [ANTLocal.IntRAM.read,comparison]

private theorem wordSame {m z : Memory} {a w : ℕ}
    (h : ∀ i<w, z (a+i)=m (a+i)) : wordValue z a w=wordValue m a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [wordValue,wordValue,h w (by omega),ih (fun i hi => h i (by omega))]

private theorem inverseWord_range (m : Memory) (a w : ℕ)
    (bits : ∀ j < w, m (a+j)=0 ∨ m (a+j)=1) :
    0 ≤ wordValue m a w ∧ wordValue m a w < 2^w := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
      obtain ⟨lower,upper⟩ := ih (fun j hj => bits j (by omega))
      rcases bits w (by omega) with h|h <;> simp [wordValue,h,pow_succ] <;> omega

private theorem trim_and_write (P : Program) (pc a w x B : ℕ) (m : Memory)
    (places : InverseReadoutPlacement P pc) (above : 64 ≤ a) (widthPos : 0<w)
    (ptr : m scanRemainder=(a:ℤ)) (width : m scanWidth=(w:ℤ))
    (digits : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1)
    (value : wordValue m a w=(x:ℤ))
    (safe : BoundedMemory m B) (room : a+w ≤ B) :
    ∃ out, BoundedPath P ⟨pc+23,m⟩ ⟨pc+52,out⟩ (16+11*w) B ∧
      outputMatches out [(1:ℤ),(x:ℤ)] := by
  obtain ⟨middle,cut,len,frame⟩ :=
    trimBlock_bounded P (pc+23) a w x B m places.trim above ptr width value digits safe room
  have nextPtr : middle scanRemainder=(a:ℤ) := by
    rw [frame _ (by decide) (by decide),ptr]
  have widthLe : bitLength (x:ℤ) ≤ w := by
    have bound := (inverseWord_range m a w digits).2
    rw [value] at bound
    have maxx : x < 2^w := by exact_mod_cast bound
    simp only [bitLength,Int.natAbs_natCast]
    exact max_le (by omega) (Nat.size_le.mpr maxx)
  have data : ∀ i < bitLength (x:ℤ), middle (a+i)=(((x/2^i)%2:ℕ):ℤ) := by
    intro i hi
    rw [frame _ (by change a+i ≠ 19;omega) (by change a+i ≠ 39;omega)]
    exact wordValue_digits m a w x digits value i (hi.trans_le widthLe)
  obtain ⟨out,serialize,correct⟩ := inverseSerialize_run P (pc+30) a x B middle places.write
    above nextPtr len data cut.output (by omega)
  have cut' : BoundedPath P ⟨pc+23,m⟩ ⟨pc+30,middle⟩ (2+6*w) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using cut
  have serialize' : BoundedPath P ⟨pc+30,middle⟩ ⟨pc+47,out⟩ (13+5*bitLength (x:ℤ)) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using serialize
  have exit : Path P ⟨pc+47,out⟩ ⟨pc+52,out⟩ 1 :=
    jumpStep (places.exit ⟨0,by decide⟩)
  exact ⟨out,((cut'.trans serialize').trans (BoundedPath.single exit serialize.output serialize.output)).widen
    (by omega),correct⟩

/-- The noncoprime branch writes the one-element canonical list [0]. -/
theorem inverseReadout_failure (P : Program) (pc B : ℕ) (m : Memory)
    (loc : Occurs P pc inverseReadoutBlock) (failed : m invSuccess=0)
    (safe : BoundedMemory m B) (one : 1 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+52,out⟩ 5 B ∧ outputMatches out [0] := by
  let places := inverseReadout_placement loc
  have branch : Path P ⟨pc,m⟩ ⟨pc+48,m⟩ 1 := by
    apply path1
    have op : P.getD pc .halt=.branch .eq (.direct invSuccess) (.constant 0) (pc+48) :=
      places.entry ⟨0,by decide⟩
    rw [step,op]
    simp [ANTLocal.IntRAM.read,comparison,failed]
  let m0 := Function.update m 0 1
  let m1 := Function.update m0 1 0
  let m2 := Function.update m1 2 1
  let out := Function.update m2 3 0
  have f0 : Path P ⟨pc+48,m⟩ ⟨pc+49,m0⟩ 1 := constStep (places.exit ⟨1,by decide⟩)
  have f1 : Path P ⟨pc+49,m0⟩ ⟨pc+50,m1⟩ 1 := constStep (places.exit ⟨2,by decide⟩)
  have f2 : Path P ⟨pc+50,m1⟩ ⟨pc+51,m2⟩ 1 := constStep (places.exit ⟨3,by decide⟩)
  have f3 : Path P ⟨pc+51,m2⟩ ⟨pc+52,out⟩ 1 := constStep (places.exit ⟨4,by decide⟩)
  have b0 : BoundedMemory m0 B := safe.write (by simpa using one)
  have b1 : BoundedMemory m1 B := b0.write (by simp)
  have b2 : BoundedMemory m2 B := b1.write (by simpa using one)
  have bo : BoundedMemory out B := b2.write (by simp)
  have saves := (((BoundedPath.single branch safe safe).trans (BoundedPath.single f0 safe b0)).trans
    (BoundedPath.single f1 b0 b1)).trans (BoundedPath.single f2 b1 b2)
  refine ⟨out,saves.trans (BoundedPath.single f3 b2 bo),?_⟩
  have form : serialize ([0]:List ℤ)=[1,0,1,0] := by decide
  intro j hj
  rw [form] at hj ⊢
  have small : j<4 := hj
  interval_cases j <;> simp [out,m2,m1,m0]

/-- The already executed extended-Euclidean loop supplies these physical words. -/
structure InverseReadoutReady (m : Memory) (a b d w n magnitude : ℕ) (negative : Bool) : Prop where
  modulusPtr : m invModulusPtr = (a : ℤ)
  magnitudePtr : m invMagnitudePtr = (b : ℤ)
  scratchPtr : m invScratchPtr = (d : ℤ)
  width : m span = (w : ℤ)
  sign : m invSign = (if negative then 1 else 0)
  modulusDigits : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1
  magnitudeDigits : ∀ i<w, m (b+i)=0 ∨ m (b+i)=1
  modulusValue : wordValue m a w = (n : ℤ)
  magnitudeValue : wordValue m b w = (magnitude : ℤ)

set_option maxHeartbeats 1450000 in
-- Read the selected physical word and retain the capacity bound during subtraction.
theorem inverseReadout_success (P : Program) (pc a b d w n magnitude B : ℕ) (m : Memory)
    (negative : Bool) (loc : Occurs P pc inverseReadoutBlock)
    (success : m invSuccess=1) (ready : InverseReadoutReady m a b d w n magnitude negative)
    (aboveA : 64 ≤ a) (aboveB : 64 ≤ b) (aboveD : 73 ≤ d) (widthPos : 0<w)
    (compatA : compatibleWords a d w) (compatB : compatibleWords b d w)
    (magnitudeLe : magnitude ≤ n) (bounded : BoundedMemory m B)
    (roomA : a+w ≤ B) (roomB : b+w ≤ B) (roomD : d+w ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+52,out⟩ (24+26*w) B ∧
      outputMatches out [(1:ℤ),((if negative then n-magnitude else magnitude : ℕ) : ℤ)] := by
  let places := inverseReadout_placement loc
  have e0 : P.getD pc .halt=.branch .eq (.direct invSuccess) (.constant 0) (pc+48) :=
    places.entry ⟨0,by decide⟩
  have e1 : P.getD (pc+1) .halt=.arithmetic .add (.direct span) (.constant 0) (.direct scanWidth) :=
    places.entry ⟨1,by decide⟩
  have e2 : P.getD (pc+2) .halt=.branch .eq (.direct invSign) (.constant 0) (pc+22) :=
    places.entry ⟨2,by decide⟩
  have enter : Path P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 := by
    apply path1
    rw [step,e0]
    simp [ANTLocal.IntRAM.read,comparison,success]
  let s := Function.update m scanWidth (w:ℤ)
  have copy : Path P ⟨pc+1,m⟩ ⟨pc+2,s⟩ 1 := directStep e1 ready.width
  have cap : BoundedMemory s B := bounded.write (by simp; omega)
  have prep := (BoundedPath.single enter bounded bounded).trans (BoundedPath.single copy bounded cap)
  have preserved (i : ℕ) (ne : i ≠ scanWidth) : s i=m i := by
    simp only [s,Function.update_of_ne ne]
  have w' : s scanWidth=(w:ℤ) := by simp [s]
  have sourceSpan : s span=(w:ℤ) := (preserved span (by decide)).trans ready.width
  have nSrc : s invModulusPtr=(a:ℤ) := (preserved _ (by decide)).trans ready.modulusPtr
  have mSrc : s invMagnitudePtr=(b:ℤ) := (preserved _ (by decide)).trans ready.magnitudePtr
  have dDst : s invScratchPtr=(d:ℤ) := (preserved _ (by decide)).trans ready.scratchPtr
  have sgn : s invSign=(if negative then 1 else 0) := (preserved _ (by decide)).trans ready.sign
  have modulusFrame (i : ℕ) : s (a+i)=m (a+i) :=
    preserved _ (by change a+i ≠ 35;omega)
  have magnitudeFrame (i : ℕ) : s (b+i)=m (b+i) :=
    preserved _ (by change b+i ≠ 35;omega)
  cases negative with
  | false =>
    have test : Path P ⟨pc+2,s⟩ ⟨pc+22,s⟩ 1 := by
      apply path1
      rw [step,e2]
      simp [ANTLocal.IntRAM.read,comparison,sgn]
    let z := Function.update s scanRemainder (b:ℤ)
    have select : Path P ⟨pc+22,s⟩ ⟨pc+23,z⟩ 1 := by
      have op : P.getD (pc+22) .halt =
          .arithmetic .add (.direct invMagnitudePtr) (.constant 0) (.direct scanRemainder) :=
        places.select ⟨2,by decide⟩
      simpa only [Nat.add_assoc,Nat.reduceAdd] using directStep op mSrc
    have zb : BoundedMemory z B := cap.write (by simp; omega)
    have zFrame (i : ℕ) : z (b+i)=m (b+i) := by
      rw [show z (b+i)=s (b+i) by simp only [z,Function.update_of_ne (by change b+i ≠ 32;omega)]]
      exact magnitudeFrame i
    obtain ⟨out,final,correct⟩ := trim_and_write P pc b w magnitude B z places aboveB widthPos
      (by simp [z]) (by simp only [z,Function.update_of_ne (by decide : scanWidth ≠ scanRemainder),w'])
      (fun i hi => by rw [zFrame]; exact ready.magnitudeDigits i hi)
      ((wordSame (fun i _ => zFrame i)).trans ready.magnitudeValue) zb roomB
    have path := ((prep.trans (BoundedPath.single test cap cap)).trans
      (BoundedPath.single select cap zb)).trans final
    exact ⟨out,path.widen (by omega),correct⟩
  | true =>
    have test : Path P ⟨pc+2,s⟩ ⟨pc+3,s⟩ 1 := by
      apply path1
      rw [step,e2]
      simp [ANTLocal.IntRAM.read,comparison,sgn]
    obtain ⟨fuel,y,_,time,execution,carryOK,bit,frame,_,_,during,equation⟩ :=
      TwoSquaresMachine.SetupWords.combine_run_with_last true P (pc+3) invModulusPtr invMagnitudePtr invScratchPtr a b d w s
        places.subtract (by decide) (by decide) (by decide)
        (by change 68<d;omega) (by change 69<d;omega) (by change 72<d;omega)
        (by omega) (by omega) nSrc mSrc dDst sourceSpan compatA compatB
        (fun i hi => by rw [modulusFrame]; exact ready.modulusDigits i hi)
        (fun i hi => by rw [magnitudeFrame]; exact ready.magnitudeDigits i hi)
    have actual : BoundedPath P ⟨pc+3,s⟩ ⟨pc+20,y⟩ (3+15*w) B := by
      refine ⟨fuel,time,?_,during B cap roomA roomB roomD⟩
      simpa only [Nat.add_assoc,Nat.reduceAdd] using execution
    have yWidth : y scanWidth=(w:ℤ) :=
      (frame _ (by unfold combineWorkRegister; decide) (.inl (by change 35<d;omega))).trans w'
    have yDst : y invScratchPtr=(d:ℤ) :=
      (frame _ (by unfold combineWorkRegister; decide) (.inl (by change 72<d;omega))).trans dDst
    have modValue : wordValue s a w=(n:ℤ) :=
      (wordSame (fun i _ => modulusFrame i)).trans ready.modulusValue
    have magValue : wordValue s b w=(magnitude:ℤ) :=
      (wordSame (fun i _ => magnitudeFrame i)).trans ready.magnitudeValue
    change wordValue y d w - (2:ℤ)^w*y carry=wordValue s a w-wordValue s b w at equation
    rw [modValue,magValue] at equation
    have hc : y carry=0 := by
      rcases carryOK with zero|one
      · exact zero
      · rw [one,mul_one] at equation
        have upper := (inverseWord_range y d w bit).2
        have nonnegative : (magnitude:ℤ) ≤ (n:ℤ) := by exact_mod_cast magnitudeLe
        omega
    have computed : wordValue y d w=((n-magnitude:ℕ):ℤ) := by
      rw [hc,mul_zero,sub_zero] at equation
      simpa only [Nat.cast_sub magnitudeLe] using equation
    let z := Function.update y scanRemainder (d:ℤ)
    have select : Path P ⟨pc+20,y⟩ ⟨pc+21,z⟩ 1 := by
      have op : P.getD (pc+20) .halt =
          .arithmetic .add (.direct invScratchPtr) (.constant 0) (.direct scanRemainder) :=
        places.select ⟨0,by decide⟩
      simpa only [Nat.add_assoc,Nat.reduceAdd] using directStep op yDst
    have jump : Path P ⟨pc+21,z⟩ ⟨pc+23,z⟩ 1 := by
      have op : P.getD (pc+21) .halt=.branch .eq (.constant 0) (.constant 0) (pc+23) :=
        places.select ⟨1,by decide⟩
      exact jumpStep op
    have zb : BoundedMemory z B := actual.output.write (by simp;omega)
    have zFrame (i : ℕ) : z (d+i)=y (d+i) := by
      simp only [z,Function.update_of_ne (by change d+i ≠ 32;omega)]
    obtain ⟨out,final,correct⟩ := trim_and_write P pc d w (n-magnitude) B z places (by omega) widthPos
      (by simp [z]) (by simp only [z,Function.update_of_ne (by decide : scanWidth ≠ scanRemainder),yWidth])
      (fun i hi => by rw [zFrame]; exact bit i hi)
      ((wordSame (fun i _ => zFrame i)).trans computed) zb roomD
    have path := ((((prep.trans (BoundedPath.single test cap cap)).trans actual).trans
      (BoundedPath.single select actual.output zb)).trans (BoundedPath.single jump zb zb)).trans final
    exact ⟨out,path.widen (by omega),correct⟩

end ANT.Ch4.InverseReadout
end

@[expose] public section
namespace ANT.Ch4.InverseReadout

open ANTLocal ANTLocal.IntRAM AdaptiveDivision
open TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

/-- Store the canonical constant result on the two zero-divisor branches. -/
def inverseWriteLiteral (i : ℕ) : List ℤ → Program
  | [] => []
  | v::vs => .arithmetic .add (.constant v) (.constant 0) (.direct i) ::
      inverseWriteLiteral (i+1) vs

def inverseGuardPrefix : Program :=
  [.arithmetic .add (.direct 2) (.constant 4) (.direct 0),
   .branch .ne (.indirect 0) (.constant 1) 18,
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .branch .ne (.indirect 0) (.constant 0) 18,
   .branch .eq (.direct 2) (.constant 1) 10] ++
    inverseWriteLiteral 0 [1,0,1,0] ++ [.halt] ++
    inverseWriteLiteral 0 [2,0,1,1,0,1,0] ++ [.halt,
      .arithmetic .add (.constant 2) (.constant 0) (.direct 0)]

def guardedInverseProgram (body : Program) : Program :=
  inverseGuardPrefix ++ body.map (euclidRelocate 19)

theorem inverseGuard_body_fetch (body : Program) (pc : ℕ) :
    (guardedInverseProgram body).getD (19+pc) .halt =
      euclidRelocate 19 (body.getD pc .halt) := by
  have len : inverseGuardPrefix.length=19 := rfl
  rw [guardedInverseProgram,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [len];omega),
    len,Nat.add_sub_cancel_left,List.getElem?_map]
  rw [List.getD_eq_getElem?_getD]
  cases body[pc]? <;> rfl

theorem inverseGuard_step_placed (body : Program) (s : State) :
    step (guardedInverseProgram body) (euclidPlace 19 s) = (step body s).map (euclidPlace 19) := by
  rw [step,step]
  change (match (guardedInverseProgram body).getD (19+s.pc) .halt with
    | .halt => _
    | .arithmetic _ _ _ _ => _
    | .branch _ _ _ _ => _)=_
  rw [inverseGuard_body_fetch]
  cases h : body.getD s.pc .halt with
  | halt => rfl
  | arithmetic op a b dest =>
    simp only [euclidRelocate,euclidPlace]
    cases ha : read s.memory a <;> simp [ha]
    case some x =>
      cases hb : read s.memory b <;> simp [hb]
      case some y =>
        cases hv : arithmetic op x y <;> simp [hv]
        case some v => cases hd : address s.memory dest <;> simp [euclidPlace,Nat.add_assoc]
  | branch op a b dest =>
    simp only [euclidRelocate,euclidPlace]
    cases ha : read s.memory a <;> simp [ha]
    case some x =>
      cases hb : read s.memory b <;> simp [hb]
      case some y => cases c : comparison op x y <;> simp [euclidPlace,Nat.add_assoc]

theorem inverseGuard_run_placed (body : Program) (s : State) (fuel : ℕ) :
    run (guardedInverseProgram body) (euclidPlace 19 s) fuel =
      (run body s fuel).map (euclidPlace 19) := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih]
    cases run body s n <;> simp [inverseGuard_step_placed]

theorem inverseGuard_placed_cap (body : Program) (s : State) (fuel B : ℕ)
    (h : CellLimit body s fuel B) :
    CellLimit (guardedInverseProgram body) (euclidPlace 19 s) fuel B := by
  intro e he t path j
  rw [inverseGuard_run_placed] at path
  cases eq : run body s e with
  | none => simp [eq] at path
  | some q =>
    have same := Option.some.inj (by simpa only [eq,Option.map_some] using path :
      some (euclidPlace 19 q) = some t)
    rw [← same]
    exact h e he q eq j

private theorem constStore {P : Program} {pc dst : ℕ} {m : Memory} {v : ℤ}
    (op : P.getD pc .halt=.arithmetic .add (.constant v) (.constant 0) (.direct dst)) :
    Path P ⟨pc,m⟩ ⟨pc+1,Function.update m dst v⟩ 1 := by
  apply path1
  rw [step,op]
  simp [ANTLocal.IntRAM.read,address,arithmetic]

private theorem inverseLiteral_run (P : Program) (pc index B : ℕ) (values : List ℤ) (m : Memory)
    (fetch : ∀ i<values.length, P.getD (pc+i) .halt = (inverseWriteLiteral index values).getD i .halt)
    (safe : BoundedMemory m B) (small : ∀ x ∈ values, x.natAbs ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+values.length,out⟩ values.length B ∧
      (∀ i<values.length, out (index+i)=values.getD i 0) ∧
      ∀ i < index, out i=m i := by
  induction values generalizing pc index m with
  | nil =>
    refine ⟨m,?_,by simp,fun _ _ => rfl⟩
    refine ⟨0,by simp,by rfl,?_⟩
    intro fuel hf state r
    have eq : fuel=0 := by simpa using hf
    subst fuel
    change some ⟨pc,m⟩=some state at r
    cases r
    exact safe
  | cons x vs ih =>
    let z := Function.update m index x
    have path : Path P ⟨pc,m⟩ ⟨pc+1,z⟩ 1 :=
      constStore (fetch 0 (by simp))
    have zb : BoundedMemory z B := safe.write (small x (by simp))
    have nextFetch (i : ℕ) (hi : i<vs.length) :
        P.getD (pc+1+i) .halt=(inverseWriteLiteral (index+1) vs).getD i .halt := by
      have next := fetch (i+1) (by simp;omega)
      change P.getD (pc+(i+1)) .halt=(inverseWriteLiteral (index+1) vs).getD i .halt at next
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using next
    obtain ⟨out,finish,bytes,frame⟩ := ih (pc+1) (index+1) z nextFetch zb
      (fun x hx => small x (by simp [hx]))
    refine ⟨out,?_,?_,?_⟩
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 vs.length] using
        ((BoundedPath.single path safe zb).trans finish)
    · intro i hi
      cases i with
      | zero => simpa [z,inverseWriteLiteral] using frame index (by omega)
      | succ j =>
        change out (index+(j+1))=vs.getD j 0
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using
          bytes j (by simpa using hi)
    · intro i hi
      exact (frame _ (by omega)).trans (Function.update_of_ne (by omega) ..)

def inverseResult (n b : ℕ) : List ℤ :=
  if Nat.Coprime b n then [1,inverseMod n b] else [0]

theorem inverseResult_zero (n : ℕ) :
    inverseResult n 0 = if n=1 then [1,0] else [0] := by
  have inv : inverseMod n 0 = 0 := by
    simp [inverseMod,Euclid.t,Euclid.row,Euclid.divisions,Euclid.trace]
  simp [inverseResult,inv]

private theorem inverseGuard_literal_fetch (body : Program) (unit : Bool) :
    ∀ i < (if unit then [2,0,1,1,0,1,0] else [1,0,1,0] : List ℤ).length,
      (guardedInverseProgram body).getD ((if unit then 10 else 5)+i) .halt =
        (inverseWriteLiteral 0 (if unit then [2,0,1,1,0,1,0] else [1,0,1,0])).getD i .halt := by
  cases unit <;> intro i hi
  · change i<4 at hi
    interval_cases i <;> rfl
  · change i<7 at hi
    interval_cases i <;> rfl

set_option maxHeartbeats 1250000 in
-- Read the actual input widths and the divisor digit before modifying the output.
theorem inverseGuard_runs (body : Program) (n b : ℕ) (positive : 0<n) :
    let P := guardedInverseProgram body
    let I := EuclidInput n b
    let ini : State := ⟨0,inputMemory I⟩
    ∃ out, BoundedPath P ini ⟨if b=0 then (if n=1 then 17 else 9) else 19,out⟩
        12 ((serialize I).length+1) ∧
      (if b=0 then outputMatches out (inverseResult n b) else out=inputMemory I) := by
  let P := guardedInverseProgram body
  let I := EuclidInput n b
  let m := inputMemory I
  let C := (serialize I).length+1
  let al := (binaryDigits n).length
  let bl := (binaryDigits b).length
  let bit := (binaryDigits b).getD 0 0
  obtain ⟨mzero,mwidth,divwidth,divbit⟩ := euclidInput_metadata n b
  have mzero : m 0=2 := mzero
  have mwidth : m 2=(al:ℤ) := mwidth
  have divwidth : m (al+4)=(bl:ℤ) := divwidth
  have divbit : m (al+5)=(bit:ℤ) := divbit
  have length : C=al+bl+6 := by change (serialize I).length+1=_; rw [euclidInput_len]
  have start : BoundedMemory m C := euclid_input_cap n b
  let m1 := Function.update m 0 ((al+4:ℕ):ℤ)
  let m2 := Function.update m1 0 ((al+5:ℕ):ℤ)
  have b1 : BoundedMemory m1 C := start.write (by simp; omega)
  have b2 : BoundedMemory m2 C := b1.write (by simp; omega)
  have f0 : P.getD 0 .halt=.arithmetic .add (.direct 2) (.constant 4) (.direct 0) := rfl
  have f1 : P.getD 1 .halt=.branch .ne (.indirect 0) (.constant 1) 18 := rfl
  have f2 : P.getD 2 .halt=.arithmetic .add (.direct 0) (.constant 1) (.direct 0) := rfl
  have f3 : P.getD 3 .halt=.branch .ne (.indirect 0) (.constant 0) 18 := rfl
  have f4 : P.getD 4 .halt=.branch .eq (.direct 2) (.constant 1) 10 := rfl
  have f18 : P.getD 18 .halt=.arithmetic .add (.constant 2) (.constant 0) (.direct 0) := rfl
  have r0 : Path P ⟨0,m⟩ ⟨1,m1⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,m1,mwidth]
  have wread : ANTLocal.IntRAM.read m1 (.indirect 0)=some (bl:ℤ) := by
    rw [ANTLocal.IntRAM.read,show m1 0=((al+4:ℕ):ℤ) by simp [m1],
      if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
    simp [m1,Function.update_of_ne (by omega:al+4 ≠ 0),divwidth]
  have r1 : Path P ⟨1,m1⟩ ⟨if bl=1 then 2 else 18,m1⟩ 1 := by
    apply path1
    rw [step,f1]
    change (ANTLocal.IntRAM.read m1 (.indirect 0)).bind (fun v =>
      some (⟨if comparison .ne v 1 then 18 else 2,m1⟩ : State)) = _
    rw [wread]
    simp [comparison]
  have boot := (BoundedPath.single r0 start b1).trans (BoundedPath.single r1 b1 b1)
  have restore (z : ℤ) : Path P ⟨18,Function.update m 0 z⟩ ⟨19,m⟩ 1 := by
    apply path1
    rw [step,f18]
    have eq : Function.update m 0 2=m := by nth_rw 1 [← mzero]; exact Function.update_eq_self _ _
    simp [ANTLocal.IntRAM.read,address,arithmetic,eq,Function.update_idem]
  by_cases wide : bl ≠ 1
  · have nz : b ≠ 0 := by intro eq; subst b; exact wide (by decide)
    rw [if_neg wide] at boot
    simp only [if_neg nz]
    exact ⟨m,(boot.trans (BoundedPath.single (restore _) b1 start)).widen (by decide),rfl⟩
  · have narrow : bl=1 := not_not.mp wide
    rw [if_pos narrow] at boot
    have r2 : Path P ⟨2,m1⟩ ⟨3,m2⟩ 1 := by
      apply path1
      rw [step,f2]
      simp [ANTLocal.IntRAM.read,address,arithmetic,m1,m2] <;> ring_nf
    have bread : ANTLocal.IntRAM.read m2 (.indirect 0)=some (bit:ℤ) := by
      rw [ANTLocal.IntRAM.read,show m2 0=((al+5:ℕ):ℤ) by simp [m2],
        if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
      simp [m2,m1,Function.update_of_ne (by omega:al+5 ≠ 0),divbit]
    have r3 : Path P ⟨3,m2⟩ ⟨if bit=0 then 4 else 18,m2⟩ 1 := by
      apply path1
      rw [step,f3]
      change (ANTLocal.IntRAM.read m2 (.indirect 0)).bind (fun v =>
        some (⟨if comparison .ne v 0 then 18 else 4,m2⟩ : State)) = _
      rw [bread]
      simp [comparison]
    have before := (boot.trans (BoundedPath.single r2 b1 b2)).trans (BoundedPath.single r3 b2 b2)
    by_cases zero : b=0
    · have bzero : bit=0 := ((euclid_zero_encoding b).mpr zero).2
      rw [if_pos bzero] at before
      have numerator : m2 2=(al:ℤ) := by simp [m2,m1,mwidth]
      have oneIff : al=1 ↔ n=1 := by
        constructor
        · intro h
          have sz : n.size=1 := by
            have eq : al=n.size := (binaryDigits_width n).trans (max_eq_right (Nat.size_pos.mpr positive))
            omega
          have power := Nat.lt_size_self n
          rw [sz] at power
          norm_num at power
          omega
        · intro h; subst n; decide
      have choice : Path P ⟨4,m2⟩ ⟨if n=1 then 10 else 5,m2⟩ 1 := by
        apply path1
        rw [step,f4]
        simp [ANTLocal.IntRAM.read,comparison,numerator,oneIff]
      have short := before.trans (BoundedPath.single choice b2 b2)
      simp only [if_pos zero]
      have result : inverseResult n b = if n=1 then [1,0] else [0] := by rw [zero,inverseResult_zero]
      rw [result]
      by_cases unit : n=1
      · simp only [if_pos unit] at short ⊢
        have fits : ∀ t ∈ ([2,0,1,1,0,1,0]:List ℤ), t.natAbs ≤ C := by
          intro t h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega
        obtain ⟨out,finish,bytes,_⟩ := inverseLiteral_run P 10 0 C [2,0,1,1,0,1,0] m2
          (inverseGuard_literal_fetch body true) b2 fits
        have combined : BoundedPath P ⟨0,m⟩ ⟨17,out⟩ 12 C :=
          (short.trans finish).widen (by decide)
        refine ⟨out,combined,?_⟩
        have form : serialize ([1,0]:List ℤ)=[2,0,1,1,0,1,0] := by decide
        intro j hj
        rw [form] at hj ⊢
        simpa only [Nat.zero_add] using bytes j hj
      · simp only [if_neg unit] at short ⊢
        have fits : ∀ t ∈ ([1,0,1,0]:List ℤ), t.natAbs ≤ C := by
          intro t h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl|rfl|rfl <;> norm_num <;> omega
        obtain ⟨out,finish,bytes,_⟩ := inverseLiteral_run P 5 0 C [1,0,1,0] m2
          (inverseGuard_literal_fetch body false) b2 fits
        have combined : BoundedPath P ⟨0,m⟩ ⟨9,out⟩ 12 C :=
          (short.trans finish).widen (by decide)
        refine ⟨out,combined,?_⟩
        have form : serialize ([0]:List ℤ)=[1,0,1,0] := by decide
        intro j hj
        rw [form] at hj ⊢
        simpa only [Nat.zero_add] using bytes j hj
    · have bbit : bit ≠ 0 := by
        intro isZero
        exact zero ((euclid_zero_encoding b).mp ⟨narrow,isZero⟩)
      rw [if_neg bbit] at before
      simp only [if_neg zero]
      exact ⟨m,(before.trans (BoundedPath.single
        (show Path P ⟨18,m2⟩ ⟨19,m⟩ 1 by simpa [m2,m1,Function.update_idem] using restore ((al+5:ℕ):ℤ))
        b2 start)).widen (by decide),rfl⟩

def PositiveInverseCertificate (body : Program) (K C : ℕ) : Prop :=
  ∀ n b : ℕ, 0<b → b<n →
    let I := EuclidInput n b
    let ini : State := ⟨0,inputMemory I⟩
    ∃ fuel final, fuel ≤ K*(bitLength n)^2 ∧
      run body ini fuel=some final ∧ body.getD final.pc .halt=.halt ∧
      outputMatches final.memory (inverseResult n b) ∧
      CellLimit body ini fuel (C*((serialize I).length+1)^2)

theorem universal_guarded_inverse (body : Program) (K C : ℕ) (Cpos : 0<C)
    (positive : PositiveInverseCertificate body K C) :
    ∀ n b : ℕ, 0<n → b<n →
      ComputesWithin (guardedInverseProgram body) (EuclidInput n b) (inverseResult n b)
        (((K+13:ℕ):ℝ)*(bitLength n:ℝ)^2) C 2 := by
  intro n b hN order
  let P := guardedInverseProgram body
  let I := EuclidInput n b
  let m := inputMemory I
  let ini : State := ⟨0,m⟩
  let N := (serialize I).length
  let W := bitLength (n:ℤ)
  have Wpos : 1 ≤ W := Nat.le_max_left _ _
  have sqPos : 1 ≤ W^2 := by rw [pow_two]; simpa using Nat.mul_le_mul Wpos Wpos
  have boundGrowth (elapsed : ℕ) : C*(N+1)^2 ≤ C*(N+elapsed+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have buffer : N+1 ≤ C*(N+1)^2 := by
    have sq : N+1 ≤ (N+1)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact sq.trans (Nat.le_mul_of_pos_left _ Cpos)
  have allotted : K*W^2+13 ≤ (K+13)*W^2 := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 13 sqPos) _
  obtain ⟨out,guard,kind⟩ := inverseGuard_runs body n b hN
  obtain ⟨g,gtime,guardRun,gb⟩ := guard
  have cap : CellLimit P ini g (C*(N+1)^2) := cellLimit_le gb buffer
  by_cases z : b=0
  · rw [if_pos z] at guardRun kind
    let s : State := ⟨if n=1 then 17 else 9,out⟩
    have finish : P.getD s.pc .halt=.halt := by
      by_cases h : n=1 <;> simp [s,h] <;> rfl
    have time : g+1 ≤ (K+13)*W^2 := by omega
    refine ⟨g+1,?_,g,s,rfl,guardRun,finish,kind,?_⟩
    · exact_mod_cast time
    · intro e he st incoming j
      exact (cap e he st incoming j).trans (boundGrowth e)
  · rw [if_neg z] at guardRun kind
    obtain ⟨f,s,ftime,reach,halts,correct,bodyCap⟩ := positive n b (Nat.pos_of_ne_zero z) order
    have head : run P ini g=some (euclidPlace 19 ini) := by rw [guardRun,kind]; rfl
    have tail : run P (euclidPlace 19 ini) f=some (euclidPlace 19 s) := by
      rw [inverseGuard_run_placed,reach]; rfl
    have whole : run P ini (g+f)=some (euclidPlace 19 s) := by rw [euclid_run_add,head]; exact tail
    have finish : P.getD (euclidPlace 19 s).pc .halt=.halt := by
      change P.getD (19+s.pc) .halt=.halt
      rw [inverseGuard_body_fetch,halts]
      rfl
    have newCap := cellLimit_append head cap (inverseGuard_placed_cap body ini f _ bodyCap)
    have time : g+f+1 ≤ (K+13)*W^2 := by change f ≤ K*W^2 at ftime; omega
    refine ⟨g+f+1,?_,g+f,euclidPlace 19 s,rfl,whole,finish,correct,?_⟩
    · exact_mod_cast time
    · intro e he st incoming j
      exact (newCap e he st incoming j).trans (boundGrowth e)

end ANT.Ch4.InverseReadout
end

@[expose] public section
namespace ANT.Ch4.InverseMachine
open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision.StoreSafety

/-- A binary word in a low-address bank-pointer register and a disjoint
heap region. The high-level integer appears only in the proof. -/
structure InverseWord (m : Memory) (reg base w : ℕ) (value : ℤ) : Prop where
  addr : m reg=(base:ℤ)
  bits : ∀ i<w, m (base+i)=0 ∨ m (base+i)=1
  value_eq : wordValue m base w=value

theorem inverseWord_range {m : Memory} {a w : ℕ}
    (bits : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1) :
    0 ≤ wordValue m a w ∧ wordValue m a w < 2^w := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
    obtain ⟨lo,hi⟩ := ih (fun i h => bits i (by omega))
    rcases bits w (by omega) with h | h
    all_goals
      rw [wordValue,h,pow_succ]
      omega

theorem inverseWord_framed {m n : Memory} {r a w : ℕ} {x : ℤ}
    (live : InverseWord m r a w x) (ptr : n r=m r)
    (frame : ∀ i<w, n (a+i)=m (a+i)) : InverseWord n r a w x := by
  refine ⟨ptr.trans live.addr,fun i h => by rw [frame _ h]; exact live.bits i h,?_⟩
  apply Eq.trans _ live.value_eq
  clear live ptr
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [wordValue,wordValue,frame _ (by omega),ih (fun i hi => frame _ (by omega))]

/-- Bounded execution of addition or subtraction with exact nonwrapped
output when the mathematical value fits the active width. -/
theorem inverseWord_combine (sub : Bool) (P : Program) (pc ar br dr a b dest w B : ℕ)
    (m : Memory) (x y : ℤ)
    (loc : Occurs P pc (combine sub ar br dr))
    (hrA : 32 ≤ ar) (hrB : 32 ≤ br) (hrD : 32 ≤ dr)
    (rA : ar < dest) (rB : br < dest) (rD : dr < dest)
    (minA : 32 ≤ a) (minB : 32 ≤ b)
    (argA : InverseWord m ar a w x) (argB : InverseWord m br b w y)
    (destAddr : m dr=(dest:ℤ)) (width : m span=(w:ℤ))
    (compatA : compatibleWords a dest w) (compatB : compatibleWords b dest w)
    (safe : StoreBound B m) (space : a+w≤B ∧ b+w≤B ∧ dest+w≤B)
    (fit : let result := if sub then x-y else x+y
      0 ≤ result ∧ result < (2:ℤ)^w) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+17,out⟩ (3+15*w) B ∧
      InverseWord out dr dest w (if sub then x-y else x+y) ∧
      (∀ i, ¬combineWorkRegister i → (i < dest ∨ dest + w ≤ i) → out i = m i) := by
  obtain ⟨t,out,_,cost,run,carry,bin,frame,_,_,bounds,equation⟩ := TwoSquaresMachine.SetupWords.combine_run_with_last sub P pc ar br dr
    a b dest w m loc hrA hrB hrD rA rB rD minA minB argA.addr argB.addr destAddr width compatA compatB
    argA.bits argB.bits
  have control : ¬combineWorkRegister dr := by
    unfold combineWorkRegister
    change ¬(dr=13 ∨ dr=19 ∨ dr=15 ∨ dr=16 ∨ dr=17 ∨ dr=18)
    omega
  refine ⟨out,⟨t,cost,run,bounds B safe space.1 space.2.1 space.2.2⟩,
    ⟨(frame dr control (.inl rD)).trans destAddr,bin,?_⟩,frame⟩
  rw [argA.value_eq,argB.value_eq] at equation
  have range := inverseWord_range bin
  rcases carry with cz|co
  · cases sub <;> simpa [cz] using equation
  · cases sub <;> simp [co] at equation fit ⊢ <;> omega

end ANT.Ch4.InverseMachine
end

@[expose] public section
namespace ANT.Ch4.InverseMachine
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety

structure CoefficientBanks (W p b a : ℕ) : Prop where
  pLo : 259+9*W ≤ p
  bLo : 259+9*W ≤ b
  aLo : 259+9*W ≤ a
  pHi : p+W ≤ 259+12*W
  bHi : b+W ≤ 259+12*W
  aHi : a+W ≤ 259+12*W
  p_b : p+W ≤ b ∨ b+W ≤ p
  p_a : p+W ≤ a ∨ a+W ≤ p
  b_a : b+W ≤ a ∨ a+W ≤ b

private theorem CoefficientBanks.rotate {W p b a : ℕ} (h : CoefficientBanks W p b a) :
    CoefficientBanks W b a p :=
  ⟨h.bLo,h.aLo,h.pLo,h.bHi,h.aHi,h.pHi,h.b_a,h.p_b.symm,h.p_a.symm⟩

structure InverseLoopState (m : Memory) (n W B x d a b u p v z old cur : ℕ)
    (negative : Bool) : Prop where
  ready : RoundReady m a b u x d
  banks : TripleBanks a b u W
  window : BankWindow a b u W
  coeff : CoefficientState m p v z W old cur negative
  mags : CoefficientBanks W p v z
  modulus : InverseWord m 68 (259+8*W) W (n:ℤ)
  quotient : m quotientBaseReg = ((259+12*W:ℕ):ℤ)
  destination : m 72 = ((259+13*W:ℕ):ℤ)
  binary : BinaryHeap (259+15*W) m
  safe : StoreBound B m

theorem roundReady_frame {m n : Memory} {a b u x d W : ℕ}
    (r : RoundReady m a b u x d) (window : BankWindow a b u W)
    (order : d ≤ x) (size : x.size+2 ≤ W)
    (keep : ∀ k, ((32 ≤ k ∧ k < 64) ∨ (259 ≤ k ∧ k < 259+3*W)) → n k = m k) :
    RoundReady n a b u x d := by
  have lo (j : ℕ) (hj : 32 ≤ j) (hj' : j < 64) : n j=m j :=
    keep j (.inl ⟨hj,hj'⟩)
  refine ⟨(lo _ (by decide) (by decide)).trans r.remPtr,
    (lo _ (by decide) (by decide)).trans r.divPtr,
    (lo _ (by decide) (by decide)).trans r.numPtr,
    (lo _ (by decide) (by decide)).trans r.numWidth,
    (lo _ (by decide) (by decide)).trans r.divWidth,?_,?_⟩
  · intro i hi
    have lower := window.uLo
    have upper := window.uHi
    rw [keep (u+i) (.inr ⟨by omega,by omega⟩)]
    exact r.numerator i hi
  · intro i hi
    have c := Nat.size_le_size order
    have lower := window.bLo
    have upper := window.bHi
    rw [keep (b+i) (.inr ⟨by omega,by omega⟩)]
    exact r.divisor i hi

private theorem coefficient_frame {m n : Memory} {p v z W old cur : ℕ} {neg : Bool}
    (s : CoefficientState m p v z W old cur neg)
    (same : ∀ k, (k=coeffPrevious ∨ k=coeffCurrent ∨ k=coeffNext ∨ k=coeffWidth ∨ k=coeffSign ∨
        (p≤k ∧ k<p+W) ∨ (v≤k ∧ k<v+W) ∨ (z≤k ∧ k<z+W)) → n k=m k) :
    CoefficientState n p v z W old cur neg := by
  have pv := inverseWord_framed (⟨s.previous,s.previousBits,s.previousValue⟩ :
    InverseWord m coeffPrevious p W (old:ℤ)) (same _ (by simp))
      (fun i hi => same _ (by omega))
  have cv := inverseWord_framed (⟨s.current,s.currentBits,s.currentValue⟩ :
    InverseWord m coeffCurrent v W (cur:ℤ)) (same _ (by simp))
      (fun i hi => same _ (by omega))
  exact ⟨pv.addr,cv.addr,(same _ (by simp)).trans s.next,(same _ (by simp)).trans s.width,
    (same _ (by simp)).trans s.sign,pv.bits,pv.value_eq,cv.bits,cv.value_eq,
    fun i hi => (same _ (by omega)).trans (s.zeroNext _ hi)⟩

def quotientCountBlock : Block :=
  blocks [ar .sub quotientCountReg (reg numeratorWidth) (reg divisorWidth),
    bump quotientCountReg]

def fullInverseLoop : Block :=
  loopUntil .eq (reg divisorWidth) (imm 0)
    (blocks [quotientCountBlock,recordingBlock,afterCoefficientRound])

structure InverseLoopLocations (P : Program) (pc : ℕ) : Prop where
  test : P.getD pc .halt = .branch .eq (reg divisorWidth) (imm 0) (pc+154)
  countSub : P.getD (pc+1) .halt =
    .arithmetic .sub (reg numeratorWidth) (reg divisorWidth) (.direct quotientCountReg)
  countSucc : P.getD (pc+2) .halt =
    .arithmetic .add (reg quotientCountReg) (imm 1) (.direct quotientCountReg)
  round : Occurs P (pc+3) recordingBlock
  replay : Occurs P (pc+87) afterCoefficientRound
  back : P.getD (pc+153) .halt = .branch .eq (imm 0) (imm 0) pc

set_option maxHeartbeats 1100000 in
private theorem set_quotient_count (P : Program) (pc x d B : ℕ) (m : Memory)
    (site : InverseLoopLocations P pc) (xw : m numeratorWidth=(x.size:ℤ)) (dw : m divisorWidth=(d.size:ℤ))
    (order : d ≤ x) (cap : x.size+1 ≤ B) (safe : StoreBound B m) :
    let t := x.size-d.size+1
    ∃ out, BoundedPath P ⟨pc+1,m⟩ ⟨pc+3,out⟩ 2 B ∧ out quotientCountReg=(t:ℤ) ∧
      ∀ i, i ≠ quotientCountReg → out i=m i := by
  let t := x.size-d.size+1
  let u := Function.update m quotientCountReg ((x.size-d.size:ℕ):ℤ)
  let out := Function.update u quotientCountReg (t:ℤ)
  have width := Nat.size_le_size order
  have one : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,u⟩ 1 B := by
    apply registerWrite_path site.countSub (m:=m) (x:=x.size) (y:=d.size)
      (z:=((x.size-d.size:ℕ):ℤ)) (i:=quotientCountReg)
    · exact congrArg some xw
    · exact congrArg some dw
    · simp [arithmetic,Int.natCast_sub width]
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using (show x.size-d.size≤B by omega)
  have two : BoundedPath P ⟨pc+2,u⟩ ⟨pc+3,out⟩ 1 B := by
    apply registerWrite_path site.countSucc (m:=u) (x:=(x.size-d.size:ℕ)) (y:=1)
      (z:=(t:ℤ)) (i:=quotientCountReg)
    · simp [ANTLocal.IntRAM.read,u]
    · rfl
    · rw [show (t:ℤ)=((x.size-d.size:ℕ):ℤ)+1 by simp [t]]
      rfl
    · rfl
    · exact boundedPath_final one
    · simpa only [Int.natAbs_natCast] using (show t≤B from by dsimp [t]; omega)
  exact ⟨out,boundedPath_trans one two,by simp only [out,Function.update_self,t],fun i hi => by
    simp only [out,u,Function.update_of_ne hi]⟩

set_option maxHeartbeats 3000000 in
theorem fullInverseLoop_run (P : Program) (pc n W B x d a b u p v z old cur : ℕ)
    (negative : Bool) (m : Memory) (site : InverseLoopLocations P pc)
    (inv : InverseLoopState m n W B x d a b u p v z old cur negative)
    (strict : d < x) (width : x.size+2 ≤ W) (nWidth : n.size+2 ≤ W)
    (room : 259+15*W ≤ B) (det : n=x*cur+d*old) :
    let final := runMagnitudes x d old cur negative
    ∃ out a' b' u' p' v' z' next,
      BoundedPath P ⟨pc,m⟩ ⟨pc+154,out⟩ (inverseLoopClock 38 41 W x d) B ∧
      InverseLoopState out n W B (Nat.gcd x d) 0 a' b' u' p' v' z' final.1 next final.2 := by
  induction d using Nat.strong_induction_on generalizing x a b u p v z old cur negative m with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      rw [inverseLoopClock,dif_pos rfl,runMagnitudes,dif_pos rfl,Nat.gcd_zero_right]
      have stop : step P ⟨pc,m⟩ = some ⟨pc+154,m⟩ := by
        unfold step
        rw [site.test]
        simp [ANTLocal.IntRAM.read,comparison,inv.ready.divWidth,Nat.size_zero]
      exact ⟨m,a,b,u,p,v,z,cur,unchangedStep stop inv.safe,inv⟩
    · have dp := Nat.pos_of_ne_zero zero
      have small := Nat.mod_lt x dp
      have wb := Nat.size_le_size strict.le
      let t := x.size-d.size+1
      let w := d.size+1
      have tW : t≤W := by dsimp [t]; omega
      have wp : 1 ≤ W := by omega
      have enter : step P ⟨pc,m⟩ = some ⟨pc+1,m⟩ := by
        unfold step
        rw [site.test]
        simp [ANTLocal.IntRAM.read,comparison,inv.ready.divWidth,(Nat.size_pos.mpr dp).ne']
      obtain ⟨qinit,counted,tSet,keep⟩ := set_quotient_count P pc x d B m site
        inv.ready.numWidth inv.ready.divWidth strict.le (by omega) inv.safe
      have unchanged (k : ℕ) (good : k<64 ∨ 259≤k) : qinit k=m k :=
        keep _ (by change k ≠ 74; omega)
      have qr : RoundReady qinit a b u x d :=
        roundReady_frame inv.ready inv.window strict.le width (by
          intro k rk
          exact unchanged k (by rcases rk with h|h <;> omega))
      have qReady : m quotientBaseReg=((259+12*W:ℕ):ℤ) := inv.quotient
      obtain ⟨recorded,dr,nextR,nextBanks,nextWindow,binR,safeR,quotReg,_,bits,frameR⟩ :=
        recording_round P (pc+3) a b u W B x d qinit site.round inv.banks inv.window qr dp strict.le width
          ((keep _ (by decide)).trans qReady) room
          (by intro k low high; rw [unchanged k (.inr low)]; exact inv.binary k low high)
          (boundedPath_final counted)
      have aUpper := inv.window.aHi
      have pLow := inv.mags.pLo
      have vLow := inv.mags.bLo
      have zLow := inv.mags.aLo
      have pUpper := inv.mags.pHi
      have vUpper := inv.mags.bHi
      have zUpper := inv.mags.aHi
      have highFrame (k : ℕ) (lo : 64≤k) (off : k≠quotientWritePtr)
          (banks : k < a ∨ a+W≤k) (quot : k < 259+12*W ∨ (259+12*W)+t≤k)
          (count : k≠quotientCountReg) : recorded k=m k :=
        (frameR k lo off banks quot).trans (keep _ count)
      have coeffR : CoefficientState recorded p v z W old cur negative := by
        apply coefficient_frame inv.coeff
        intro k relevant
        simp only [coeffPrevious,coeffCurrent,coeffNext,coeffWidth,coeffSign] at relevant
        exact highFrame _ (by omega) (by change k≠76;omega)
          (by have b0 := inv.window.aLo; omega)
          (by omega) (by change k≠74;omega)
      have tStill : recorded coeffCount=(t:ℤ) := by
        have preserveCount := frameR 74 (by decide) (by decide)
          (.inl (by have h := inv.window.aLo;omega)) (.inl (by omega))
        exact preserveCount.trans tSet
      have roomP : p+W ≤ B := pUpper.trans (by omega)
      have roomV : v+W ≤ B := vUpper.trans (by omega)
      have roomZ : z+W ≤ B := zUpper.trans (by omega)
      have geometry : AfterGeometry (259+12*W) p v z t W B :=
        ⟨⟨by omega,by omega,by omega,by omega,roomV,roomZ,.inr zUpper,inv.mags.b_a⟩,
          by omega,roomP,inv.mags.p_a,inv.mags.p_b⟩
      have magnitude := magnitude_step_bounds n x d old cur dp strict.le det
      have nFit : n < 2^W := (Nat.lt_size_self n).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      have sumFit : old+(x/d)*cur < 2^W := magnitude.2.2.trans_lt nFit
      have quotFit : x/d < 2^t := by
        have reduced := (euclidean_division_column_width x d dp strict.le).1
        have xx := AdaptiveDivision.bitLength_nat_pos x (dp.trans_le strict.le)
        have dd := AdaptiveDivision.bitLength_nat_pos d dp
        rw [xx,dd] at reduced
        exact (reducedSeed_quotient_fits reduced).2
      obtain ⟨after,coef,coefReady,coefFrame⟩ :=
        afterCoefficientRound_run P (pc+87) (259+12*W) p v z W t (x/d) old cur B negative recorded
          site.replay geometry coeffR quotReg tStill bits quotFit sumFit safeR
      have safeA := boundedPath_final coef
      have preserve (k : ℕ) (lo : 32≤k) (hi : k < 259+9*W)
          (avoid : k≠coeffPrevious ∧ k≠coeffCurrent ∧ k≠coeffNext ∧ k≠coeffSign ∧
            k≠coeffCursor ∧ k≠coeffSaved ∧ k≠clearSaved) : after k=recorded k :=
        coefFrame k lo avoid.1 avoid.2.1 avoid.2.2.1 avoid.2.2.2.1 avoid.2.2.2.2.1
          avoid.2.2.2.2.2.1 avoid.2.2.2.2.2.2 (.inl (by omega)) (.inl (by omega))
      have preserveOld : RoundReady after u a b d (x%d) :=
        roundReady_frame nextR nextWindow small.le (by omega) (by
          intro k rk
          have lo : 32 ≤ k := by rcases rk with h|h <;> omega
          have hi : k < 259+9*W := by rcases rk with h|h <;> omega
          apply preserve k lo hi
          simp only [coeffPrevious,coeffCurrent,coeffNext,coeffSign,coeffCursor,coeffSaved,clearSaved]
          rcases rk with h|h <;> omega)
      have stableCoeffControl (k : ℕ) (which : k=68 ∨ k=72 ∨ k=73) : after k=recorded k := by
        apply preserve k (by rcases which with h|h|h <;> omega)
          (by rcases which with h|h|h <;> omega)
        rcases which with rfl|rfl|rfl <;> decide
      have modR : InverseWord recorded 68 (259+8*W) W (n:ℤ) := by
        apply inverseWord_framed inv.modulus
        · exact highFrame _ (by decide) (by decide) (.inl (by have := inv.window.aLo;omega))
            (.inl (by omega)) (by decide)
        · intro i hi
          exact highFrame _ (by omega) (by change 259+8*W+i≠76;omega)
            (.inr (by omega)) (.inl (by omega)) (by change 259+8*W+i≠74;omega)
      have modA : InverseWord after 68 (259+8*W) W (n:ℤ) := by
        apply inverseWord_framed modR (stableCoeffControl _ (.inl rfl))
        intro i hi
        apply preserve _ (by omega) (by omega)
        simp only [coeffPrevious,coeffCurrent,coeffNext,coeffSign,coeffCursor,coeffSaved,clearSaved]
        omega
      have destA : after 72=((259+13*W:ℕ):ℤ) :=
        (stableCoeffControl _ (.inr (.inl rfl))).trans ((highFrame _ (by decide) (by decide)
          (.inl (by have := inv.window.aLo;omega)) (.inl (by omega)) (by decide)).trans inv.destination)
      have goodA : InverseLoopState after n W B d (x%d) u a b v z p cur (old+(x/d)*cur) (!negative) :=
        ⟨preserveOld,nextBanks,nextWindow,coefReady,inv.mags.rotate,modA,
          (stableCoeffControl _ (.inr (.inr rfl))).trans quotReg,destA,
          afterFrame_heap binR coefReady coefFrame,safeA⟩
      have back : step P ⟨pc+153,after⟩ = some ⟨pc,after⟩ := by
        unfold step
        rw [site.back]
        rfl
      obtain ⟨out,a',b',u',p',v',z',last,finalRun,finalState⟩ :=
        ih (x%d) small d u a b v z p cur (old+(x/d)*cur) (!negative) after goodA small
          (by omega) (magnitude_det_step n x d old cur det)
      have rotateGcd : Nat.gcd x d = Nat.gcd d (x%d) := by
        rw [Nat.gcd_comm x d,Nat.gcd_rec]
        exact Nat.gcd_comm _ _
      rw [runMagnitudes,dif_neg zero,rotateGcd,inverseLoopClock,dif_neg zero]
      refine ⟨out,a',b',u',p',v',z',last,?_,finalState⟩
      have chain := boundedPath_trans (unchangedStep enter inv.safe)
        (boundedPath_trans counted (boundedPath_trans dr
          (boundedPath_trans (by simpa only [Nat.add_assoc] using coef)
            (boundedPath_trans (unchangedStep back safeA) finalRun))))
      apply boundedPath_mono chain
      have c := afterCoefficientClock_le t W wp
      dsimp only [actualRoundClock]
      let rest := inverseLoopClock 38 41 W d (x%d)
      change 1+(2+((21+13*w+t*(23+32*w))+((16+(20*W+t*(12+23*W)))+(1+rest)))) ≤
        22+13*w+t*(20+32*w) + 38*W*t + 41*W + rest
      have extra : 3*t≤3*W*t := Nat.mul_le_mul_right _ (by omega)
      nlinarith only [c,extra,(show 3≤5*W by omega)]

end ANT.Ch4.InverseMachine
end

@[expose] public section
namespace ANT.Ch4.InverseMachine
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety

/-- Fixed registers for the modulus, signed coefficient magnitudes, and
staging banks. They are separate from the registers of the restoring tape. -/
def inverseSetupCode : Program :=
  [.arithmetic .add (.direct numeratorWidth) (.constant 2) (.direct 82),
   .arithmetic .add (.direct 82) (.constant 0) (.direct span),
   .arithmetic .mul (.direct 82) (.constant 8) (.direct 68),
   .arithmetic .add (.direct 68) (.constant 259) (.direct 68),
   .arithmetic .mul (.direct 82) (.constant 9) (.direct 69),
   .arithmetic .add (.direct 69) (.constant 259) (.direct 69),
   .arithmetic .mul (.direct 82) (.constant 10) (.direct 92),
   .arithmetic .add (.direct 92) (.constant 259) (.direct 92),
   .arithmetic .mul (.direct 82) (.constant 11) (.direct 93),
   .arithmetic .add (.direct 93) (.constant 259) (.direct 93),
   .arithmetic .mul (.direct 82) (.constant 12) (.direct quotientBaseReg),
   .arithmetic .add (.direct quotientBaseReg) (.constant 259) (.direct quotientBaseReg),
   .arithmetic .mul (.direct 82) (.constant 13) (.direct 72),
   .arithmetic .add (.direct 72) (.constant 259) (.direct 72),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 70)]

def inverseSetupBlock : Block :=
  ⟨15, fun _ => inverseSetupCode.map Instr.deterministic⟩

/-- The six high-bank bases are calculated from the actual input-width
header. The setup touches no digit and does not change the Euclid controls. -/
theorem inverseSetup_run (P : Program) (pc n B : ℕ) (m : Memory)
    (location : Occurs P pc inverseSetupBlock)
    (width : m numeratorWidth=(n.size:ℤ))
    (safe : StoreBound B m) (room : 259+15*(n.size+2)≤B) :
    let W := n.size+2
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+15,out⟩ 15 B ∧
      out span=(W:ℤ) ∧ out 82=(W:ℤ) ∧ out 68=((259+8*W:ℕ):ℤ) ∧
      out 69=((259+9*W:ℕ):ℤ) ∧ out 92=((259+10*W:ℕ):ℤ) ∧
      out 93=((259+11*W:ℕ):ℤ) ∧ out quotientBaseReg=((259+12*W:ℕ):ℤ) ∧
      out 72=((259+13*W:ℕ):ℤ) ∧ out 70=1 ∧
      (∀ i, 32 ≤ i → i < 64 → out i = m i) ∧
      (∀ i, 259 ≤ i → out i = m i) := by
  let W := n.size+2
  have bounds (k : ℕ) (hk : k ≤ 15) : W*k+259≤B := by
    change 259+15*W ≤ B at room
    calc
      W*k+259 ≤ W*15+259 := Nat.add_le_add_right (Nat.mul_le_mul_left W hk) _
      _ = 259+15*W := by rw [Nat.mul_comm W 15,Nat.add_comm]
      _ ≤ B := room
  have WC : (W:ℤ) = (n.size:ℤ)+2 := by simp [W]
  let m1 := Function.update m 82 (W : ℤ)
  let m2 := Function.update m1 span (W : ℤ)
  let m3 := Function.update m2 68 ((W : ℤ) * 8)
  let m4 := Function.update m3 68 ((W : ℤ) * 8 + 259)
  let m5 := Function.update m4 69 ((W : ℤ) * 9)
  let m6 := Function.update m5 69 ((W : ℤ) * 9 + 259)
  let m7 := Function.update m6 92 ((W : ℤ) * 10)
  let m8 := Function.update m7 92 ((W : ℤ) * 10 + 259)
  let m9 := Function.update m8 93 ((W : ℤ) * 11)
  let m10 := Function.update m9 93 ((W : ℤ) * 11 + 259)
  let m11 := Function.update m10 quotientBaseReg ((W : ℤ) * 12)
  let m12 := Function.update m11 quotientBaseReg ((W : ℤ) * 12 + 259)
  let m13 := Function.update m12 72 ((W : ℤ) * 13)
  let m14 := Function.update m13 72 ((W : ℤ) * 13 + 259)
  let m15 := Function.update m14 70 (1 : ℤ)
  have fetch (i : Fin 15) : P.getD (pc+i.val) .halt = inverseSetupCode.getD i.val .halt := by
    simpa [inverseSetupBlock,deterministicCode,Function.comp_def] using location i
  have t0 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m1⟩ 1 B := by
    have op : P.getD (pc) .halt =
        .arithmetic .add (.direct numeratorWidth) (.constant 2) (.direct 82) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨0,by decide⟩
    apply registerWrite_path (i:=82) (x:=(n.size:ℤ)) (y:=2) (m:=m) (z:=(W : ℤ)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact safe
    · have b := bounds 1 (by decide)
      simpa only [Int.natAbs_natCast] using (show W≤B by omega)
  have t1 : BoundedPath P ⟨pc+1,m1⟩ ⟨pc+2,m2⟩ 1 B := by
    have op : P.getD (pc+1) .halt =
        .arithmetic .add (.direct 82) (.constant 0) (.direct span) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨1,by decide⟩
    apply registerWrite_path (i:=span) (x:=(W:ℤ)) (y:=0) (m:=m1) (z:=(W : ℤ)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t0
    · have b := bounds 1 (by decide)
      simpa only [Int.natAbs_natCast] using (show W≤B by omega)
  have t2 : BoundedPath P ⟨pc+2,m2⟩ ⟨pc+3,m3⟩ 1 B := by
    have op : P.getD (pc+2) .halt =
        .arithmetic .mul (.direct 82) (.constant 8) (.direct 68) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨2,by decide⟩
    apply registerWrite_path (i:=68) (x:=(W:ℤ)) (y:=8) (m:=m2) (z:=((W : ℤ) * 8)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t1
    · have b := bounds 8 (by decide)
      rw [show (W:ℤ)*8 = (↑(W*8:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      omega
  have t3 : BoundedPath P ⟨pc+3,m3⟩ ⟨pc+4,m4⟩ 1 B := by
    have op : P.getD (pc+3) .halt =
        .arithmetic .add (.direct 68) (.constant 259) (.direct 68) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨3,by decide⟩
    apply registerWrite_path (i:=68) (x:=((W:ℤ)*8)) (y:=259) (m:=m3) (z:=((W : ℤ) * 8 + 259)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t2
    · have b := bounds 8 (by decide)
      rw [show (W:ℤ)*8+259 = (↑(W*8+259:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      exact b
  have t4 : BoundedPath P ⟨pc+4,m4⟩ ⟨pc+5,m5⟩ 1 B := by
    have op : P.getD (pc+4) .halt =
        .arithmetic .mul (.direct 82) (.constant 9) (.direct 69) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨4,by decide⟩
    apply registerWrite_path (i:=69) (x:=(W:ℤ)) (y:=9) (m:=m4) (z:=((W : ℤ) * 9)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t3
    · have b := bounds 9 (by decide)
      rw [show (W:ℤ)*9 = (↑(W*9:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      omega
  have t5 : BoundedPath P ⟨pc+5,m5⟩ ⟨pc+6,m6⟩ 1 B := by
    have op : P.getD (pc+5) .halt =
        .arithmetic .add (.direct 69) (.constant 259) (.direct 69) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨5,by decide⟩
    apply registerWrite_path (i:=69) (x:=((W:ℤ)*9)) (y:=259) (m:=m5) (z:=((W : ℤ) * 9 + 259)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t4
    · have b := bounds 9 (by decide)
      rw [show (W:ℤ)*9+259 = (↑(W*9+259:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      exact b
  have t6 : BoundedPath P ⟨pc+6,m6⟩ ⟨pc+7,m7⟩ 1 B := by
    have op : P.getD (pc+6) .halt =
        .arithmetic .mul (.direct 82) (.constant 10) (.direct 92) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨6,by decide⟩
    apply registerWrite_path (i:=92) (x:=(W:ℤ)) (y:=10) (m:=m6) (z:=((W : ℤ) * 10)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t5
    · have b := bounds 10 (by decide)
      rw [show (W:ℤ)*10 = (↑(W*10:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      omega
  have t7 : BoundedPath P ⟨pc+7,m7⟩ ⟨pc+8,m8⟩ 1 B := by
    have op : P.getD (pc+7) .halt =
        .arithmetic .add (.direct 92) (.constant 259) (.direct 92) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨7,by decide⟩
    apply registerWrite_path (i:=92) (x:=((W:ℤ)*10)) (y:=259) (m:=m7) (z:=((W : ℤ) * 10 + 259)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m7,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t6
    · have b := bounds 10 (by decide)
      rw [show (W:ℤ)*10+259 = (↑(W*10+259:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      exact b
  have t8 : BoundedPath P ⟨pc+8,m8⟩ ⟨pc+9,m9⟩ 1 B := by
    have op : P.getD (pc+8) .halt =
        .arithmetic .mul (.direct 82) (.constant 11) (.direct 93) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨8,by decide⟩
    apply registerWrite_path (i:=93) (x:=(W:ℤ)) (y:=11) (m:=m8) (z:=((W : ℤ) * 11)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m8,m7,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t7
    · have b := bounds 11 (by decide)
      rw [show (W:ℤ)*11 = (↑(W*11:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      omega
  have t9 : BoundedPath P ⟨pc+9,m9⟩ ⟨pc+10,m10⟩ 1 B := by
    have op : P.getD (pc+9) .halt =
        .arithmetic .add (.direct 93) (.constant 259) (.direct 93) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨9,by decide⟩
    apply registerWrite_path (i:=93) (x:=((W:ℤ)*11)) (y:=259) (m:=m9) (z:=((W : ℤ) * 11 + 259)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m9,m8,m7,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t8
    · have b := bounds 11 (by decide)
      rw [show (W:ℤ)*11+259 = (↑(W*11+259:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      exact b
  have t10 : BoundedPath P ⟨pc+10,m10⟩ ⟨pc+11,m11⟩ 1 B := by
    have op : P.getD (pc+10) .halt =
        .arithmetic .mul (.direct 82) (.constant 12) (.direct quotientBaseReg) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨10,by decide⟩
    apply registerWrite_path (i:=quotientBaseReg) (x:=(W:ℤ)) (y:=12) (m:=m10) (z:=((W : ℤ) * 12)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t9
    · have b := bounds 12 (by decide)
      rw [show (W:ℤ)*12 = (↑(W*12:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      omega
  have t11 : BoundedPath P ⟨pc+11,m11⟩ ⟨pc+12,m12⟩ 1 B := by
    have op : P.getD (pc+11) .halt =
        .arithmetic .add (.direct quotientBaseReg) (.constant 259) (.direct quotientBaseReg) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨11,by decide⟩
    apply registerWrite_path (i:=quotientBaseReg) (x:=((W:ℤ)*12)) (y:=259) (m:=m11) (z:=((W : ℤ) * 12 + 259)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t10
    · have b := bounds 12 (by decide)
      rw [show (W:ℤ)*12+259 = (↑(W*12+259:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      exact b
  have t12 : BoundedPath P ⟨pc+12,m12⟩ ⟨pc+13,m13⟩ 1 B := by
    have op : P.getD (pc+12) .halt =
        .arithmetic .mul (.direct 82) (.constant 13) (.direct 72) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨12,by decide⟩
    apply registerWrite_path (i:=72) (x:=(W:ℤ)) (y:=13) (m:=m12) (z:=((W : ℤ) * 13)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t11
    · have b := bounds 13 (by decide)
      rw [show (W:ℤ)*13 = (↑(W*13:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      omega
  have t13 : BoundedPath P ⟨pc+13,m13⟩ ⟨pc+14,m14⟩ 1 B := by
    have op : P.getD (pc+13) .halt =
        .arithmetic .add (.direct 72) (.constant 259) (.direct 72) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨13,by decide⟩
    apply registerWrite_path (i:=72) (x:=((W:ℤ)*13)) (y:=259) (m:=m13) (z:=((W : ℤ) * 13 + 259)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t12
    · have b := bounds 13 (by decide)
      rw [show (W:ℤ)*13+259 = (↑(W*13+259:ℕ):ℤ) by push_cast <;> rfl,Int.natAbs_natCast]
      exact b
  have t14 : BoundedPath P ⟨pc+14,m14⟩ ⟨pc+15,m15⟩ 1 B := by
    have op : P.getD (pc+14) .halt =
        .arithmetic .add (.constant 1) (.constant 0) (.direct 70) := by
      simpa [inverseSetupCode,Nat.add_zero] using fetch ⟨14,by decide⟩
    apply registerWrite_path (i:=70) (x:=1) (y:=0) (m:=m14) (z:=(1 : ℤ)) op
    · simp [ANTLocal.IntRAM.read,span,numeratorWidth,quotientBaseReg,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,width]
    · rfl
    · simp [arithmetic,WC]
    · rfl
    · exact boundedPath_final t13
    · have b := bounds 1 (by decide)
      simp; omega
  refine ⟨m15,(boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) t11) t12) t13) t14),?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (intro i lower upper)
  all_goals try (intro i high)
  all_goals
    simp (disch := omega) [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,
      span,quotientBaseReg,W,Function.update_apply] <;> push_cast <;> ring

end ANT.Ch4.InverseMachine
end

@[expose] public section
namespace ANT.Ch4.InverseMachine
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety

def inverseInitCopy : Block :=
  combine false scanNumerator 68 68

def inverseInitDigit : Block :=
  storeAt coeffCurrent (imm 1)

theorem initialized_inverse_state (P : Program) (pc n d B : ℕ) (m : Memory)
    (order : d ≤ n) (setup : Occurs P pc inverseSetupBlock)
    (copy : Occurs P (pc+15) inverseInitCopy)
    (digit : Occurs P (pc+32) inverseInitDigit)
    (r : RoundReady m (259+2*(n.size+2)) (259+(n.size+2)) 259 n d)
    (banks : TripleBanks (259+2*(n.size+2)) (259+(n.size+2)) 259 (n.size+2))
    (room : 259+15*(n.size+2) ≤ B) (safe : StoreBound B m)
    (binary : ∀ j, 259 ≤ j → 0 ≤ m j ∧ m j ≤ 1)
    (zero : ∀ j, 259+3*(n.size+2) ≤ j → m j=0) :
    let W := n.size+2
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+33,out⟩ (19+15*W) B ∧
      InverseLoopState out n W B n d (259+2*W) (259+W) 259
        (259+9*W) (259+10*W) (259+11*W) 0 1 true := by
  let W := n.size+2
  let M := 259+8*W
  let L := 259+9*W
  let C := 259+10*W
  let A := 259+11*W
  let D := 259+13*W
  have wp : 0 < W := by dsimp [W]; omega
  have geometry : BankWindow (259+2*W) (259+W) 259 W := by
    constructor <;> omega
  obtain ⟨u,prepared,spanEq,widthEq,modPtr,prevPtr,currPtr,nextPtr,qPtr,destPtr,sign,frame,high⟩ :=
    inverseSetup_run P pc n B m setup r.numWidth safe room
  have old : RoundReady u (259+2*W) (259+W) 259 n d :=
    roundReady_frame r geometry order (by rfl) (by
      intro i listed
      rcases listed with ⟨lo,hi⟩ | ⟨lo,_⟩
      · exact frame i lo hi
      · exact high i lo)
  have nFits : n < 2^W :=
    (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [W];omega))
  have asWord : InverseWord u scanNumerator 259 W (n:ℤ) := by
    refine ⟨old.numPtr,?_,?_⟩
    · intro i hi
      rw [old.numerator i hi]
      have h := Nat.mod_lt (n/2^i) (by decide : 0 < 2)
      have choose : (n/2^i)%2=0 ∨ (n/2^i)%2=1 := by omega
      rcases choose with zeroBit|oneBit
      · left; rw [zeroBit]; rfl
      · right; rw [oneBit]; rfl
    · rw [highPrefix_value u n 259 0 W (fun i hi => by simpa using old.numerator i hi),
        pow_zero,Nat.div_one,Nat.mod_eq_of_lt nFits]
  have upZero (i : ℕ) (big : 259+3*W ≤ i) : u i=0 :=
    (high i (by omega)).trans (zero i big)
  have zeros {m : Memory} {p : ℕ} (h : ∀ i < W, m (p+i)=0) :
      wordValue m p W=0 := by
    rw [highPrefix_value m 0 p 0 W]
    · simp
    · intro i hi
      simp [h _ hi]
  have blank : InverseWord u 68 M W 0 := by
    refine ⟨modPtr,fun i hi => .inl (upZero _ (by dsimp [M];omega)),?_⟩
    exact zeros (fun i hi => upZero _ (by dsimp [M];omega))
  have fits : 0 ≤ (n:ℤ)+0 ∧ (n:ℤ)+0 < (2:ℤ)^W := by
    constructor
    · simp
    · simpa using (show (n:ℤ) < (2:ℤ)^W from by exact_mod_cast nFits)
  obtain ⟨v,copyPlan,modSum,copyFrame⟩ :=
    inverseWord_combine false P (pc+15) scanNumerator 68 68 259 M M W B u n 0 copy
      (by decide) (by decide) (by decide) (by dsimp [M,scanNumerator];omega)
      (by dsimp [M];omega) (by dsimp [M];omega) (by decide) (by dsimp [M];omega)
      asWord blank modPtr spanEq (.inr (.inl (by dsimp [M];omega))) (.inl rfl)
      (boundedPath_final prepared) (by dsimp [M];omega) (by simpa using fits)
  have keep (i : ℕ) (small : 32 ≤ i) (apart : i < M ∨ M+W ≤ i) : v i=u i := by
    apply copyFrame i ?_ apart
    simp [combineWorkRegister,lane,ptr,xDigit,yDigit,value,carry]
    omega
  let out := Function.update v C 1
  have startOne : P.getD (pc+32) .halt =
      .arithmetic .add (.constant 1) (.constant 0) (.indirect coeffCurrent) := by
    exact digit ⟨0,by decide⟩
  have vCurrent : v coeffCurrent=(C:ℤ) :=
    (keep _ (by decide) (.inl (by dsimp [C,M,coeffCurrent];omega))).trans currPtr
  have initOne : BoundedPath P ⟨pc+32,v⟩ ⟨pc+33,out⟩ 1 B := by
    apply registerWrite_path startOne (m:=v) (i:=C) (x:=1) (y:=0) (z:=1)
    · rfl
    · rfl
    · rfl
    · rw [address,vCurrent]
      simp only [Int.natCast_nonneg,if_true,Int.toNat_natCast]
    · exact boundedPath_final copyPlan
    · change 1 ≤ B
      omega
  have afterCurrent (i : ℕ) (low : 32 ≤ i) (apart : i < M ∨ M+W ≤ i) (off : i ≠ C) :
      out i=u i := (Function.update_of_ne off _ _).trans (keep i low apart)
  have lowFrame (i : ℕ) (low : 32 ≤ i) (hi : i < 259) : out i=u i :=
    afterCurrent i low (.inl (by dsimp [M];omega)) (by dsimp [C];omega)
  have curTop (i : ℕ) (hi : i < W) : out (C+i) = if i=0 then 1 else 0 := by
    by_cases first : i=0
    · subst i; simp [out]
    · rw [if_neg first,afterCurrent _ (by dsimp [C];omega)
        (.inr (by dsimp [M,C];omega)) (by omega)]
      exact upZero _ (by dsimp [C];omega)
  have finalR : RoundReady out (259+2*W) (259+W) 259 n d :=
    roundReady_frame old geometry order le_rfl (by
      intro i related
      rcases related with ⟨lo,hi⟩ | ⟨lo,hi⟩
      · exact lowFrame _ lo (by omega)
      · exact afterCurrent _ (by omega) (.inl (by dsimp [M];omega)) (by dsimp [C];omega))
  have oldIsZero (i : ℕ) (hi : i < W) : out (L+i)=0 := by
    rw [afterCurrent _ (by dsimp [L];omega) (.inr (by dsimp [L,M];omega)) (by dsimp [L,C];omega)]
    exact upZero _ (by dsimp [L];omega)
  have nextIsZero (i : ℕ) (hi : i < W) : out (A+i)=0 := by
    rw [afterCurrent _ (by dsimp [A];omega) (.inr (by dsimp [A,M];omega)) (by dsimp [A,C];omega)]
    exact upZero _ (by dsimp [A];omega)
  have cValue : wordValue out C W = (1:ℤ) := by
    have exactBits (i : ℕ) (hi : i < W) :
        out (C+i)=(((1/2^(0+i))%2:ℕ):ℤ) := by
      rw [curTop _ hi]
      by_cases index : i=0
      · subst i; decide
      · simp only [Nat.zero_add,if_neg index]
        have top : 1 < 2^i := (Nat.lt_size_self 1).trans_le
          (Nat.pow_le_pow_right (by decide) (by change 1 ≤ i;omega))
        simp [Nat.div_eq_of_lt top]
    rw [highPrefix_value out 1 C 0 W exactBits,pow_zero,Nat.div_one]
    have fit : 1 < 2^W := (Nat.lt_size_self 1).trans_le
      (Nat.pow_le_pow_right (by decide) (by change 1 ≤ W;omega))
    simp [Nat.mod_eq_of_lt fit]
  have coeff : CoefficientState out L C A W 0 1 true := by
    refine ⟨(lowFrame _ (by decide) (by decide)).trans prevPtr,
      (lowFrame _ (by decide) (by decide)).trans currPtr,
      (lowFrame _ (by decide) (by decide)).trans nextPtr,
      (lowFrame _ (by decide) (by decide)).trans widthEq,
      (lowFrame _ (by decide) (by decide)).trans sign,
      fun i hi => .inl (oldIsZero i hi), zeros oldIsZero, ?_, cValue,nextIsZero⟩
    intro i hi
    rw [curTop _ hi]
    by_cases idx : i=0 <;> simp [idx]
  have modVal : InverseWord v 68 M W (n:ℤ) := by simpa using modSum
  have modOut : InverseWord out 68 M W (n:ℤ) := by
    apply inverseWord_framed modVal
    · apply Function.update_of_ne
      dsimp [C];omega
    · intro i hi
      apply Function.update_of_ne
      dsimp [M,C];omega
  have allBin : BinaryHeap (259+15*W) out := by
    intro i lo top
    by_cases inM : M ≤ i ∧ i < M+W
    · have idx : i-M < W := by omega
      obtain z|o := modOut.bits (i-M) idx
      · rw [show M+(i-M)=i by omega] at z
        simp [z]
      · rw [show M+(i-M)=i by omega] at o
        simp [o]
    · by_cases isC : i=C
      · subst i; simp [out]
      · rw [afterCurrent _ (by omega) (by omega) isC,high i lo]
        exact binary i lo
  have gain : CoefficientBanks W L C A := by
    dsimp [L,C,A]
    constructor <;> omega
  have copyPath : BoundedPath P ⟨pc+15,u⟩ ⟨pc+32,v⟩ (3+15*W) B := by
    simpa only [Nat.add_assoc] using copyPlan
  refine ⟨out,?_ ,⟨finalR,banks,geometry,coeff,gain,modOut,
    (lowFrame _ (by decide) (by decide)).trans qPtr,
    (lowFrame _ (by decide) (by decide)).trans destPtr,allBin,boundedPath_final initOne⟩⟩
  exact boundedPath_mono (boundedPath_trans prepared (boundedPath_trans copyPath initOne)) (by omega)

end ANT.Ch4.InverseMachine
end

@[expose] public section
namespace ANT.Ch4.InverseMachine
open ANTLocal ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety
open InverseReadout

/-- The final nonzero remainder has width one exactly when it is one. -/
def inverseStatusBlock : Block :=
  blocks [put span (reg coeffWidth),put invSuccess (imm 0),
    skipOn .ne (reg numeratorWidth) (imm 1) (put invSuccess (imm 1))]

private theorem inverseStatus_run (P : Program) (pc x W B : ℕ) (m : Memory)
    (loc : Occurs P pc inverseStatusBlock)
    (pcWidth : m numeratorWidth=(x.size:ℤ)) (w : m coeffWidth=(W:ℤ))
    (positive : 0<x) (one : 1≤B) (room : W≤B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+4,out⟩ 4 B ∧
      out span=(W:ℤ) ∧ out invSuccess=(if x=1 then 1 else 0) ∧
      ∀ k, k ≠ span → k ≠ invSuccess → out k=m k := by
  let s := Function.update m span (W:ℤ)
  let p := Function.update s invSuccess 0
  have f0 : P.getD pc .halt = .arithmetic .add (reg coeffWidth) (imm 0) (.direct span) := by
    have h : P.getD (pc+0) .halt = .arithmetic .add (reg coeffWidth) (imm 0) (.direct span) :=
      loc ⟨0,by decide⟩
    simpa only [Nat.add_zero] using h
  have f1 : P.getD (pc+1) .halt = .arithmetic .add (imm 0) (imm 0) (.direct invSuccess) :=
    loc ⟨1,by decide⟩
  have f2 : P.getD (pc+2) .halt = .branch .ne (reg numeratorWidth) (imm 1) (pc+4) :=
    loc ⟨2,by decide⟩
  have f3 : P.getD (pc+3) .halt = .arithmetic .add (imm 1) (imm 0) (.direct invSuccess) :=
    loc ⟨3,by decide⟩
  have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B :=
    registerWrite_path f0 (congrArg some w) rfl (by simp [arithmetic]) rfl safe
      (by simpa only [Int.natAbs_natCast] using room)
  have second : BoundedPath P ⟨pc+1,s⟩ ⟨pc+2,p⟩ 1 B :=
    registerWrite_path f1 rfl rfl rfl rfl (boundedPath_final first) (Nat.zero_le B)
  have size_eq : p numeratorWidth=(x.size:ℤ) := by
    simp [p,s,invSuccess,span,numeratorWidth,pcWidth]
  have size_one : x.size=1 ↔ x=1 := by
    constructor
    · intro sz
      have low := Nat.lt_size_self x
      rw [sz] at low
      change x < 2 at low
      omega
    · rintro rfl
      decide
  by_cases h : x=1
  · let out := Function.update p invSuccess 1
    have smaller : step P ⟨pc+2,p⟩ = some ⟨pc+3,p⟩ := by
      unfold step
      rw [f2]
      simp [ANTLocal.IntRAM.read,comparison,size_eq,size_one.mpr h]
    have fourth : BoundedPath P ⟨pc+3,p⟩ ⟨pc+4,out⟩ 1 B :=
      registerWrite_path f3 rfl rfl rfl rfl (boundedPath_final second) one
    refine ⟨out,boundedPath_trans first (boundedPath_trans second (boundedPath_trans
      (unchangedStep smaller (boundedPath_final second)) fourth)),?_,?_,?_⟩
    · simp [out,p,s,invSuccess,span]
    · simp [out,h]
    · intro k ks ki
      simp only [out,p,s,Function.update_of_ne ks,Function.update_of_ne ki]
  · have larger : step P ⟨pc+2,p⟩ = some ⟨pc+4,p⟩ := by
      unfold step
      rw [f2]
      have sz : (x.size:ℤ) ≠ 1 := by exact_mod_cast (mt size_one.mp h)
      simp [ANTLocal.IntRAM.read,comparison,size_eq,sz]
    have run := boundedPath_trans first (boundedPath_trans second
      (unchangedStep larger (boundedPath_final second)))
    refine ⟨p,boundedPath_mono run (by decide),by simp [p,s,invSuccess,span],by simp [p,h],?_⟩
    intro k ks ki
    simp only [p,s,Function.update_of_ne ks,Function.update_of_ne ki]

/-- Fixed executable positive-input tape. The exterior dispatch handles zero
from the canonical serialized input before this tape is entered. -/
def positiveInverseBody : Program :=
  ScalarEuclid.relocationCode ++
    deterministicCode (bankBootBlock.emit 9) ++
    deterministicCode (inverseSetupBlock.emit 21) ++
    deterministicCode (inverseInitCopy.emit 36) ++
    deterministicCode (inverseInitDigit.emit 53) ++
    deterministicCode (fullInverseLoop.emit 54) ++
    deterministicCode (inverseStatusBlock.emit 208) ++
    deterministicCode (inverseReadoutBlock.emit 212) ++ [.halt]

private theorem positive_inverse_slice (pc : ℕ) (b : Block)
    (prefixLength : (positiveInverseBody.take pc).length=pc)
    (blockLength : (deterministicCode (b.emit pc)).length=b.length)
    (layout : positiveInverseBody=positiveInverseBody.take pc ++ deterministicCode (b.emit pc) ++
      positiveInverseBody.drop (pc+b.length)) :
    Occurs positiveInverseBody pc b := by
  intro i
  have hi : i.val < (deterministicCode (b.emit pc)).length := by simpa [blockLength] using i.isLt
  change positiveInverseBody.getD (pc+i.val) .halt = (deterministicCode (b.emit pc)).getD i.val .halt
  conv_lhs => rw [layout, List.append_assoc]
  have offset : (positiveInverseBody.take pc).length ≤ pc+i.val := by
    rw [prefixLength]
    exact Nat.le_add_right _ _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right offset,
    prefixLength,Nat.add_sub_cancel_left,List.getElem?_append_left hi]

private theorem positive_inverse_relocation :
    ∀ i < 9, positiveInverseBody.getD i .halt =
      (deterministicCode ((setup false).emit 0)).getD i .halt := by
  intro i hi
  interval_cases i <;> rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
private theorem inverse_loop_locations : InverseLoopLocations positiveInverseBody 54 := by
  refine ⟨rfl,rfl,rfl,?_,?_,rfl⟩
  · exact positive_inverse_slice 57 recordingBlock rfl rfl rfl
  · exact positive_inverse_slice 141 afterCoefficientRound rfl rfl rfl

private theorem inputSquare_room (n b : ℕ) (h : 0<n) :
    259+15*(n.size+2) ≤ serializedEnvelope n b := by
  rw [serializedEnvelope,input_width_accounting,bitLength_nat_pos n h]
  have under : n.size+1 ≤ n.size + bitLength b + 5 + 1 := by omega
  have sq : n.size + bitLength b + 5 + 1 ≤ (n.size + bitLength b + 5 + 1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16000 in
theorem positive_inverse_certificate : PositiveInverseCertificate positiveInverseBody 4096 1048576 := by
  intro n b bp bn
  let P := positiveInverseBody
  let W := n.size+2
  let B := serializedEnvelope n b
  let c := runMagnitudes n b 0 1 true
  let g := Nat.gcd n b
  have np := bp.trans bn
  have room : 259+15*W ≤ B := inputSquare_room n b np
  have locBoot : Occurs P 9 bankBootBlock := positive_inverse_slice 9 bankBootBlock rfl rfl rfl
  have locSetup : Occurs P 21 inverseSetupBlock := positive_inverse_slice 21 inverseSetupBlock rfl rfl rfl
  have locCopy : Occurs P 36 inverseInitCopy := positive_inverse_slice 36 inverseInitCopy rfl rfl rfl
  have locDigit : Occurs P 53 inverseInitDigit := positive_inverse_slice 53 inverseInitDigit rfl rfl rfl
  have locStatus : Occurs P 208 inverseStatusBlock := positive_inverse_slice 208 inverseStatusBlock rfl rfl rfl
  have locOutput : Occurs P 212 inverseReadoutBlock := positive_inverse_slice 212 inverseReadoutBlock rfl rfl rfl
  obtain ⟨boot,bpath,banks,ready,binary,zero⟩ :=
    positiveBoot_bounded_framed P n b bp bn.le positive_inverse_relocation locBoot
  have firstBase : 259+(n.size+2)+(n.size+2) = 259+2*(n.size+2) := by omega
  rw [firstBase] at ready banks
  obtain ⟨start,init,ready'⟩ := initialized_inverse_state P 21 n b B boot bn.le locSetup locCopy
    locDigit ready banks room (boundedPath_final bpath) binary zero
  obtain ⟨res,a',b',u',p',v',z',last,loop,live⟩ :=
    fullInverseLoop_run P 54 n W B n b (259+2*W) (259+W) 259
      (259+9*W) (259+10*W) (259+11*W) 0 1 true start inverse_loop_locations ready'
      bn le_rfl le_rfl room (by simp)
  have posG : 0<g := Nat.gcd_pos_of_pos_left _ np
  obtain ⟨status,flag,wLive,gLive,same⟩ := inverseStatus_run P 208 g W B res locStatus
    live.ready.numWidth live.coeff.width posG (by omega) (by omega) live.safe
  have control (i : ℕ) (lo : 64 ≤ i) (ne : i≠71) : status i=res i :=
    same i (by change i≠5;omega) (by exact ne)
  have cop : Nat.Coprime b n ↔ g=1 := by
    simp [g,Nat.Coprime,Nat.gcd_comm b n]
  have finish : ∃ out, BoundedPath P ⟨212,status⟩ ⟨264,out⟩ (24+26*W) B ∧
      outputMatches out (inverseResult n b) := by
    by_cases h : g=1
    · have eff : InverseReadoutReady status (259+8*W) p' (259+13*W) W n c.1 c.2 := by
        refine ⟨(control _ (by decide) (by decide)).trans live.modulus.addr,
          (control _ (by decide) (by decide)).trans live.coeff.previous,
          (control _ (by decide) (by decide)).trans live.destination,wLive,
          (control _ (by decide) (by decide)).trans live.coeff.sign,?_,?_,?_,?_⟩
        · intro i hi
          rw [control _ (by omega) (by omega)]
          exact live.modulus.bits i hi
        · intro i hi
          have pl := live.mags.pLo
          rw [control _ (by omega) (by omega)]
          exact live.coeff.previousBits i hi
        · exact (inverseWord_framed live.modulus (control _ (by decide) (by decide))
            (fun i hi => control _ (by omega) (by omega))).value_eq
        · have pl := live.mags.pLo
          have word : InverseWord res coeffPrevious p' W (c.1:ℤ) :=
            ⟨live.coeff.previous,live.coeff.previousBits,live.coeff.previousValue⟩
          apply (inverseWord_framed word (control _ (by decide) (by decide))
            (fun i hi => control _ (by omega) (by omega))).value_eq
      have formula := inverseMod_from_positive_magnitude n b bp bn
      change 0<c.1 ∧ 2*c.1≤n ∧ inverseMod n b =
        (if c.2 then ((n-c.1:ℕ):ℤ) else (c.1:ℤ)) at formula
      have mag : c.1≤n := by have half := formula.2.1; omega
      have pb := live.mags.pHi
      have pl := live.mags.pLo
      obtain ⟨out,path,result⟩ := inverseReadout_success P 212 (259+8*W) p' (259+13*W) W n c.1 B
        status c.2 locOutput (by simpa [h] using gLive) eff (by omega) (by omega) (by omega) (by omega)
        (.inr (.inl (by omega))) (.inr (.inl (by omega))) mag
        (boundedPath_final flag) (by omega) (by omega) (by omega)
      have inverse := formula.2.2
      unfold inverseResult
      rw [if_pos (cop.mpr h), show inverseMod n b =
        ((if c.2 then n-c.1 else c.1 : ℕ):ℤ) by by_cases eq : c.2=true <;> simpa [eq] using inverse]
      exact ⟨out,path,result⟩
    · obtain ⟨out,path,result⟩ := inverseReadout_failure P 212 B status locOutput
        (by simpa [h] using gLive) (boundedPath_final flag) (by omega)
      rw [inverseResult,if_neg (mt cop.mp h)]
      exact ⟨out,boundedPath_mono path (by omega),result⟩
  obtain ⟨out,readback,output⟩ := finish
  have full := boundedPath_trans bpath (boundedPath_trans init
    (boundedPath_trans loop (boundedPath_trans flag readback)))
  obtain ⟨fuel,used,path,bounded⟩ := full
  refine ⟨fuel,⟨264,out⟩,?_,path,rfl,output,bounded⟩
  have lenN := bitLength_nat_pos n np
  have lenB := bitLength_nat_pos b bp
  have wN : W ≤ 3*bitLength (n:ℤ) := by
    rw [lenN]
    have sz := Nat.size_pos.mpr np
    dsimp [W]
    omega
  have solve := inverseLoopClock_quadratic 38 41 W n b 3 bn.le wN
  have bWidth : bitLength (b:ℤ)≤bitLength (n:ℤ) := by rw [lenN,lenB]; exact Nat.size_le_size bn.le
  have smallL : bitLength (n:ℤ) ≤ (bitLength (n:ℤ))^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by unfold bitLength; omega)
  have reloc : relocationTicks n b ≤ 10*bitLength (n:ℤ)+20 := by
    rw [relocationTicks,input_width_accounting]
    omega
  have baseL : 1 ≤ bitLength (n:ℤ) := Nat.le_max_left _ _
  omega

end ANT.Ch4.InverseMachine
end

@[expose] public section
open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- The actual RAM rejects a noninvertible input, or writes the canonical
inverse with its success flag. Arithmetic storage is binary and the whole
run takes at most a constant times the squared bit length. -/
theorem modular_inverse_algorithm :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧ ∀ n b : ℕ,
      0 < n → b < n →
        ComputesWithin program [(n : ℤ), (b : ℤ)]
          (if Nat.Coprime b n then [1, inverseMod n b] else [0])
          (K * (bitLength n : ℝ) ^ 2) C d := by
  refine ⟨InverseReadout.guardedInverseProgram InverseMachine.positiveInverseBody,
    4109, by norm_num, 1048576, 2, by decide, ?_⟩
  intro n b hn hb
  have checked := InverseReadout.universal_guarded_inverse InverseMachine.positiveInverseBody
    4096 1048576 (by decide) InverseMachine.positive_inverse_certificate n b hn hb
  simpa [InverseReadout.inverseResult, AdaptiveDivision.EuclidInput] using checked

end ANT.Ch4
end
