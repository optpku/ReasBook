/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSTrialData
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCompare
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicStage
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.TrialSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSBounds

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM (NaturalWord)
open Cyclic

def trialTape (pc equal unequal : ℕ) : Program :=
  trialSetupCode pc ++
  (modulusPadCode ++
  (sparseWordCode (pc+18) 200 (imm 1) ++
  (sparsePairCode (pc+38) 201 228 ++
  (deterministicCode (powerWithGlobals.emit (pc+61)) ++
  (sparsePairCode (pc+432) 203 residueReg ++
  (comparisonSetupCode ++ compareWordsCode (pc+458) equal unequal))))))

abbrev trialTapeLength := (464 : ℕ)
theorem powerTape_length (pc : ℕ) :
    (deterministicCode (powerWithGlobals.emit pc)).length=371 :=
  (power_with_globals_sized pc).trans rfl

theorem trialTape_length (pc equal unequal : ℕ) :
    (trialTape pc equal unequal).length=trialTapeLength := by
  simp only [trialTape,List.length_append,trialSetupCode_length,
    sparseWordCode_length,sparsePairCode_length,powerTape_length]
  rfl

def perTrialTicks (L r : ℕ) : ℕ :=
  let w := L+1
  40 + 3*vectorMoveTicks r w + 48*w + powerWithGlobalsTicks r w L +
    6*vectorCells r w

structure TrialReady (n j : ℕ) (m : Memory) : Prop where
  saved : SavedInput n m
  selected : m selectedReg=(aksAdmissibleR n:ℤ)
  residue : m residueReg=((n%aksAdmissibleR n:ℕ):ℤ)
  index : m trialReg=(j:ℤ)
  heap : BinaryHeap (trialStop n.size (aksAdmissibleR n)) m

theorem vectorWord_transport {m out : Memory} {base r w : ℕ} {v : Fin r→ℕ}
    (vec : VectorWord m base w v)
    (same : ∀ i, base ≤ i → i < base+vectorCells r w → out i=m i) :
    VectorWord out base w v := by
  intro i
  apply (vec i).transport
  intro j hj
  have ⟨lo,hi⟩ := coefficient_below base w i
  exact same _ (by omega) (by omega)

theorem sparsePair_reduced {j n r k : ℕ} (hn : 1 < n) (hj : j < n) :
    ∀ i : Fin r, sparsePair j k i < n := by
  intro i
  unfold sparsePair
  split <;> (first | omega | (split <;> omega))

open scoped Classical in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem trialTape_run (P : Program) (pc equal unequal n j B : ℕ) (m : Memory)
    (loc : Placed P pc (trialTape pc equal unequal)) (hn : 1 < n)
    (cop : n.Coprime (aksAdmissibleR n)) (jR : j ≤ aksAdmissibleR n) (jN : j < n)
    (state : TrialReady n j m) (room : trialStop n.size (aksAdmissibleR n) ≤ B)
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩
      ⟨if aksCongruence n (aksAdmissibleR n) j then equal else unequal,out⟩
      (perTrialTicks n.size (aksAdmissibleR n)) B ∧ TrialReady n j out := by
  let L := n.size
  let r := aksAdmissibleR n
  let w := L+1
  let span := vectorCells r w
  let t := workBase L
  let a := accumulatorBase t w
  let b := fixedBase t r w
  let s := squareBase t r w
  let c := rhsBase L r
  let env := trialEnvelope L r
  let stop := trialStop L r
  let modulus := inputBase L
  change stop ≤ B at room
  have rLarge : 1 < r := (aksAdmissibleR_spec n hn).1
  have rPos : 0 < r := by omega
  have wPos : 0 < w := by dsimp [w];omega
  have nPos : 0 < n := by omega
  have rmod : n%r < r := Nat.mod_lt _ rPos
  have rmodPos : 0 < n%r := by
    by_contra! h
    have d : r∣n := Nat.dvd_of_mod_eq_zero (by omega)
    have hGcd := Nat.gcd_eq_right d
    have hGcd' : n.gcd r=1 := cop
    omega
  have ordered : modulus+w ≤ t := archive_before_workspace L
  have aEq : t+2*w=a := rfl
  have bEq : a+span=b := rfl
  have sEq : b+span=s := rfl
  have cEq : s+span=c := rfl
  have envEq : c+span=env := rfl
  have stopEq : stop=265+5*env := rfl
  have mLow : 1024 ≤ inputBase n.size := by unfold inputBase;omega
  have mLow' : 1024 ≤ modulus := mLow
  have wroom : 2*r ≤ env := by
    have h := Nat.mul_le_mul_left r (show 2 ≤ 2*w by omega)
    change r*2 ≤ span at h
    omega
  have rroom : r ≤ B := by omega
  have room' : env ≤ B := by omega
  have layout : PowerGeometry r a b s t modulus w L env stop B rPos :=
    power_workspace rPos (by omega) ordered (by dsimp [w];omega) wPos
      (by omega) (by omega) (by omega) (by omega)
  have jFit : j < 2^(2*w) := by
    have nFit : n < 2^L := Nat.lt_size_self n
    exact (jN.trans nFit).trans_le (Nat.pow_le_pow_right (by decide)
      (show L ≤ 2*w by dsimp [w];omega))
  have oneFit : 1 < 2^(2*w) := Nat.one_lt_two_pow (by omega)
  unfold trialTape at loc
  obtain ⟨atSetup,rest⟩ := placed_append loc
  rw [trialSetupCode_length] at rest
  obtain ⟨atPad,rest⟩ := placed_append rest
  rw [show modulusPadCode.length=2 from rfl] at rest
  obtain ⟨atA,rest⟩ := placed_append rest
  rw [sparseWordCode_length] at rest
  obtain ⟨atB,rest⟩ := placed_append rest
  rw [sparsePairCode_length] at rest
  obtain ⟨atPow,rest⟩ := placed_append rest
  rw [powerTape_length] at rest
  obtain ⟨atC,rest⟩ := placed_append rest
  rw [sparsePairCode_length] at rest
  obtain ⟨atComparison,atCompare⟩ := placed_append rest
  rw [show comparisonSetupCode.length=3 from rfl] at atCompare
  obtain ⟨x0,pre0,cfg,frame0⟩ := trialSetup_run atSetup state.saved state.selected safe room'
  have preserve0 (i : ℕ) (hi : i < 183 ∨ 242 < i) : x0 i=m i := by
    apply frame0
    simp [trialSetupWrites,CRT.BinaryMerge.ControlWrite.copy,CRT.BinaryMerge.ControlWrite.literal]
    omega
  have saved0 : SavedInput n x0 := by
    apply state.saved.frame
    intro i hi
    change (50 ≤ i ∧ i≤53) ∨ (modulus ≤ i ∧ i < modulus+L) at hi
    exact preserve0 i (by omega)
  have heap0 : BinaryHeap stop x0 := fun i h1 h2 =>
    preserve0 i (Or.inr (by omega)) ▸ state.heap i h1 h2
  obtain ⟨x1,pre1,numWord,heap1,saved1,frame1⟩ :=
    modulusPad_run P (pc+16) n B stop x0 atPad saved0 nPos (by change modulus+L ≤ B; dsimp [w] at ordered;omega)
      (boundedPath_final pre0) heap0
  have low1 (i : ℕ) (hi : i < 69) : x1 i=m i :=
    (frame1 i (by omega) (by omega)).trans (preserve0 i (Or.inl (by omega)))
  have ctrl1 (i : ℕ) (low : i < 229 ∨ 229 < i) (hi : i < 259) : x1 i=x0 i :=
    frame1 i (by omega) (by omega)
  have canWord1 : NaturalWord x1 modulus L n := saved_input_binary saved1 (by omega)
  obtain ⟨x2,makeA,wordA,heap2,frameA⟩ := sparseWord_run P (pc+18) r w 200 a 1 stop B x1
    (imm 1) atA (by decide) (by decide) (by intros;rfl) rPos (by omega)
    (by omega) (by omega) oneFit (by omega)
    ((ctrl1 200 (by decide) (by decide)).trans cfg.a)
    ((ctrl1 186 (by decide) (by decide)).trans cfg.stride)
    ((ctrl1 194 (by decide) (by decide)).trans cfg.span) heap1 (boundedPath_final pre1)
  have keepA (i : ℕ) (hah : i < 121 ∨ 123 < i) (hhi : i < 210 ∨ 214 < i) (lo : i < a) :
      x2 i=x1 i := frameA i hah hhi (Or.inl lo)
  have low2 (i : ℕ) (hi : i < 69) : x2 i=m i :=
    (keepA i (Or.inl (by omega)) (Or.inl (by omega)) (by omega)).trans (low1 i hi)
  have reg2 (i : ℕ) (lo : 128 ≤ i) (hi : i < 259) (h : i < 210 ∨ 215 < i) (ne : i≠229) :
      x2 i=x0 i := (keepA i (Or.inr (by omega)) (h.imp id (by omega)) (by omega)).trans
        (ctrl1 i (by omega) hi)
  obtain ⟨x3,makeB,wordB,heap3,frameB⟩ := sparsePair_run P (pc+38) r w 201 228 b j 1 stop B
    x2 atB (by decide) (by decide) (by decide) (by decide) rPos wPos (by decide) rLarge
    (by omega) (by omega) (by omega) jFit (by omega)
    ((reg2 201 (by decide) (by decide) (by decide) (by decide)).trans cfg.b)
    ((reg2 186 (by decide) (by decide) (by decide) (by decide)).trans cfg.stride)
    ((reg2 194 (by decide) (by decide) (by decide) (by decide)).trans cfg.span)
    ((low2 _ (by decide)).trans state.index)
    ((reg2 228 (by decide) (by decide) (by decide) (by decide)).trans cfg.initialBit)
    heap2 (boundedPath_final makeA)
  have keepB (i : ℕ) (h1 : i < 121 ∨ 123 < i) (h2 : i < 210 ∨ 215 < i) (hi : i < b) :
      x3 i=x2 i := frameB i h1 h2 (Or.inl hi)
  have low3 (i : ℕ) (hi : i < 69) : x3 i=m i :=
    (keepB i (Or.inl (by omega)) (Or.inl (by omega)) (by omega)).trans (low2 i hi)
  have reg3 (i : ℕ) (lo : 128 ≤ i) (hi : i < 259) (h : i < 210 ∨ 215 < i) (ne : i≠229) :
      x3 i=x0 i := (keepB i (Or.inr (by omega)) h (by omega)).trans (reg2 i lo hi h ne)
  have archive3 (i : ℕ) (lo : modulus ≤ i) (hi : i < modulus+w) : x3 i=x1 i :=
    (keepB i (Or.inr (by omega)) (Or.inr (by omega)) (by omega)).trans
      (keepA i (Or.inr (by omega)) (Or.inr (by omega)) (by omega))
  have reg183 := (reg3 183 (by decide) (by decide) (by decide) (by decide)).trans cfg.work
  have reg184 := (reg3 184 (by decide) (by decide) (by decide) (by decide)).trans cfg.modulus
  have reg185 := (reg3 185 (by decide) (by decide) (by decide) (by decide)).trans cfg.width
  have reg186 := (reg3 186 (by decide) (by decide) (by decide) (by decide)).trans cfg.stride
  have reg189 := (reg3 189 (by decide) (by decide) (by decide) (by decide)).trans cfg.degree
  have reg194 := (reg3 194 (by decide) (by decide) (by decide) (by decide)).trans cfg.span
  have reg195 := (reg3 195 (by decide) (by decide) (by decide) (by decide)).trans cfg.exponentBase
  have reg196 := (reg3 196 (by decide) (by decide) (by decide) (by decide)).trans cfg.exponentLength
  have reg200 := (reg3 200 (by decide) (by decide) (by decide) (by decide)).trans cfg.a
  have reg201 := (reg3 201 (by decide) (by decide) (by decide) (by decide)).trans cfg.b
  have reg202 := (reg3 202 (by decide) (by decide) (by decide) (by decide)).trans cfg.scratch
  have zero240 := (reg3 240 (by decide) (by decide) (by decide) (by decide)).trans cfg.zero
  have one241 := (reg3 241 (by decide) (by decide) (by decide) (by decide)).trans cfg.one
  have seed242 := (reg3 242 (by decide) (by decide) (by decide) (by decide)).trans cfg.heapStart
  change x3 186=((2*w:ℕ):ℤ) at reg186
  have controls : PowerControls x3 n r a b s t modulus w L :=
    ⟨⟨reg189,reg183,reg184,reg185,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using reg186,
      reg194,numWord.transport (fun i hi => archive3 _ (by omega) (by omega)),
      zero240,one241,seed242⟩,reg195,reg196,reg200,reg201,reg202,
      canWord1.transport (fun i hi => archive3 _ (by omega) (by dsimp [w];omega))⟩
  have wordA' := vectorWord_transport wordA (fun i h1 h2 =>
    keepB i (.inr (by omega)) (.inr (by omega)) (by omega))
  obtain ⟨x4,v,runPow,valueV,reducedV,heap4,eval,framePreserved,frameChanged⟩ :=
    power_with_globals_run (occurs_of_placed atPow (power_with_globals_sized _)) layout controls wordA' wordB
      (fun i => by unfold sparseConstant; split <;> omega) (sparsePair_reduced hn jN)
      (sparseConstant_one rPos) nPos (input_twice_fits n) (by dsimp [w];omega)
      heap3 (boundedPath_final makeB)
  have low4 (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 69) : x4 i=m i :=
    (framePreserved i h1 h2).trans (low3 i h2)
  have keepPow (i : ℕ) (lo : 168 ≤ i) (h : ¬powerChanges i) (hi : i < a) (hT : i < t) :
      x4 i=x3 i := frameChanged i lo h (.inl hi) (.inl (by omega)) (.inl hT)
  have one186 : x4 186=((2*w:ℕ):ℤ) :=
    (keepPow 186 (by decide) (by unfold powerChanges productChanges multiplyChanges addressReg;decide)
      (by omega) (by omega)).trans reg186
  have one194 : x4 194=(span:ℤ) :=
    (keepPow 194 (by decide) (by unfold powerChanges productChanges multiplyChanges addressReg;decide)
      (by omega) (by omega)).trans reg194
  have one203 : x4 203=(c:ℤ) :=
    (keepPow 203 (by decide) (by unfold powerChanges productChanges multiplyChanges addressReg;decide)
      (by omega) (by omega)).trans
      ((reg3 203 (by decide) (by decide) (by decide) (by decide)).trans cfg.rhs)
  have one200 : x4 200=(a:ℤ) :=
    (keepPow 200 (by decide) (by unfold powerChanges productChanges multiplyChanges addressReg;decide)
      (by omega) (by omega)).trans reg200
  obtain ⟨x5,makeC,wordC,heap5,frameC⟩ := sparsePair_run P (pc+432) r w 203 residueReg c j (n%r)
    stop B x4 atC (by decide) (by decide) (by decide) (by decide) rPos wPos rmodPos rmod
    (by omega) (by omega) (by omega) jFit (by omega)
    one203 one186 one194 ((low4 _ (by decide) (by decide)).trans state.index)
    ((low4 _ (by decide) (by decide)).trans state.residue) heap4 (boundedPath_final runPow)
  have belowC (i : ℕ) (lo : i < 210 ∨ 215 < i) (h : i < 121 ∨ 123 < i) (hi : i < c) :
      x5 i=x4 i := frameC i h lo (.inl hi)
  obtain ⟨x6,preCmp,cA,cC,cCount,frameD⟩ := comparisonSetup_run P (pc+455) a c span B x5
    atComparison ((belowC _ (by decide) (by decide) (by omega)).trans one200)
    ((belowC _ (by decide) (by decide) (by omega)).trans one203)
    ((belowC _ (by decide) (by decide) (by omega)).trans one194) (boundedPath_final makeC)
  have vectorsA : VectorWord x6 a w v := vectorWord_transport valueV (fun i h1 h2 =>
    (frameD i (.inr (by omega))).trans (belowC i (.inr (by omega)) (.inr (by omega)) (by omega)))
  have vectorsC : VectorWord x6 c w (sparsePair (r:=r) j (n%r)) :=
    vectorWord_transport wordC (fun i h1 _ => frameD i (.inr (by omega)))
  have relation : (∀ i < span, x6 (a+i)=x6 (c+i)) ↔ aksCongruence n r j :=
    (vectorWord_eq_iff vectorsA vectorsC wPos).trans
    (congruence_is_vector_equation rLarge hn jN (by omega) v reducedV eval)
  obtain ⟨out,runCmp,frameE⟩ := compareWords_run P (pc+458) equal unequal a c span B
    x6 atCompare (by omega) (by omega) (by omega) (by omega) cA cC cCount (boundedPath_final preCmp)
  have resultPath : BoundedPath P ⟨pc+458,x6⟩
      ⟨if aksCongruence n r j then equal else unequal,out⟩ (6*span+1) B := by
    by_cases pass : aksCongruence n r j
    · have same : ∀ i < span, x6 (a+i)=x6 (c+i) := relation.mpr pass
      rw [if_pos pass]
      simpa only [if_pos same] using runCmp
    · have diff : ¬ (∀ i < span, x6 (a+i)=x6 (c+i)) := fun h => pass (relation.mp h)
      rw [if_neg pass]
      simpa only [if_neg diff] using runCmp
  have lowOut (i : ℕ) (lo : 50 ≤ i) (hi : i < 69) : out i=m i :=
    (frameE i (Or.inl (by omega))).trans ((frameD i (Or.inl (by omega))).trans
      ((belowC i (Or.inl (by omega)) (Or.inl (by omega)) (by omega)).trans (low4 i lo hi)))
  have archiveOut (i : ℕ) (lo : modulus ≤ i) (hi : i < modulus+L) : out i=x1 i := by
    have unchanged : ¬ powerChanges i := by
      unfold powerChanges productChanges multiplyChanges addressReg
      omega
    exact (frameE i (Or.inr (by omega))).trans ((frameD i (Or.inr (by omega))).trans
      ((belowC i (Or.inr (by omega)) (Or.inr (by omega)) (by omega)).trans
        ((keepPow i (by omega) unchanged (by omega) (by dsimp [w] at ordered;omega)).trans
          (archive3 i lo (by dsimp [w];omega)))))
  have savedOut : SavedInput n out := by
    apply saved1.frame
    intro i hi
    change (50 ≤ i ∧ i ≤ 53) ∨ (modulus ≤ i ∧ i < modulus+L) at hi
    rcases hi with low|high
    · exact (lowOut i low.1 (by omega)).trans (low1 i (by omega)).symm
    · exact archiveOut i high.1 high.2
  have heapOut : BinaryHeap stop out := fun i lo hi => by
    rw [frameE i (Or.inr (by omega)),frameD i (Or.inr (by omega))]
    exact heap5 i lo hi
  refine ⟨out,boundedPath_mono (boundedPath_trans pre0 (boundedPath_trans pre1
    (boundedPath_trans makeA (boundedPath_trans makeB (boundedPath_trans runPow
    (boundedPath_trans makeC (boundedPath_trans preCmp resultPath))))))) ?_,
    ⟨savedOut,(lowOut _ (by decide) (by decide)).trans state.selected,
      (lowOut _ (by decide) (by decide)).trans state.residue,
      (lowOut _ (by decide) (by decide)).trans state.index,heapOut⟩⟩
  change 16+(2+((vectorMoveTicks r w+16*w+4)+((vectorMoveTicks r w+16*w+7)+
    (powerWithGlobalsTicks r w L+((vectorMoveTicks r w+16*w+7)+(3+(6*span+1))))))) ≤
      40+3*vectorMoveTicks r w+48*w+powerWithGlobalsTicks r w L+6*span
  omega

set_option maxRecDepth 2000 in
theorem perTrialTicks_bound (L r : ℕ) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    perTrialTicks L r+8 ≤ 10000*(r+1)^2*(L+1)^3 := by
  let w := L+1
  let q := r*(2*w)
  let target := (r+1)^2*(L+1)^3
  have hpow : powerWithGlobalsTicks r w L ≤ 3400*r^2*L^3 := power_ticks_bound r L hr hL
  have hW : 1 ≤ w := by dsimp [w];omega
  have rPow : r ≤ (r+1)^2 := by nlinarith only [Nat.zero_le (r*r)]
  have wPow : w ≤ (L+1)^3 := by
    change w ≤ w^3
    simpa only [pow_one] using (Nat.pow_le_pow_right hW (by decide : 1 ≤ 3))
  have qLe : q ≤ 2*target := by
    calc
      _ = 2*(r*w) := by unfold q; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul rPow wPow)
  have wLe : w ≤ target := by
    have one : 1 ≤ (r+1)^2 := Nat.succ_le_of_lt (by positivity)
    exact wPow.trans (by simpa using Nat.mul_le_mul_right ((L+1)^3) one)
  have rLe : r^2*L^3 ≤ target :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have rCalc : 3400*r^2*L^3 ≤ 3400*target := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ rLe
  have targetPos : 1 ≤ target := by exact Nat.succ_le_of_lt (by dsimp [target];positivity)
  unfold perTrialTicks vectorMoveTicks
  rw [Nat.mul_assoc 10000]
  change 40+3*(4+6*q)+48*w+powerWithGlobalsTicks r w L+6*q+8 ≤ 10000*target
  have total (q w p target : ℕ) (hq : q≤2*target) (hw : w ≤ target)
      (hp : p≤3400*target) (ht : 1 ≤ target) :
      40+3*(4+6*q)+48*w+p+6*q+8≤10000*target := by omega
  exact total q w (powerWithGlobalsTicks r w L) target qLe wLe (hpow.trans rCalc) targetPos

end AKS.IntProgram
