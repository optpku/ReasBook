/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedOutput
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM CRT.SerialIO ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine

private theorem signed_width (a : ℤ) :
    (serializeInteger a).length=2+(binaryDigits a.natAbs).length := by
  simp [serializeInteger]; omega

/-- The digit reader starts on the width. The sign is retained independently. -/
private theorem skipFirstSign {m : Memory} {start : ℕ} {a : ℤ} {tail : List ℤ}
    (valid : EncodedSuffix m start (a::tail)) : EncodedSuffix m start ((a.natAbs:ℤ)::tail) := by
  intro j lo hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have absId : |a|.natAbs=a.natAbs := Int.natAbs_abs a
  apply (valid (j+1) (by omega) (by simpa [payload,serializeInteger,absId] using hi)).trans
  simp [payload,serializeInteger,List.getD,absId]

private theorem signed_read_bound {m : Memory} {start B : ℕ} {x : ℤ} {tail : List ℤ}
    (live : ReadRemaining m start (x::tail)) (safe : StoreBound B m) :
    start+3+(binaryDigits x.natAbs).length ≤ B := by
  have h := safe sourceEnd
  rw [live.finish,Int.natAbs_natCast] at h
  simp only [payload,List.flatMap_cons,List.length_append,signed_width] at h
  omega

set_option maxHeartbeats 2000000 in
theorem read_signed_pair_run (P : Program) (entry modReg remReg start a b B : ℕ) (modulus residue : ℤ)
    (tail : List ℤ) (m : Memory) (loc : PairLocated P entry modReg remReg)
    (regA : 210 ≤ modReg) (regAhi : modReg < 246)
    (regB : 210 ≤ remReg) (regBbelow : remReg < 212)
    (bankA : m modReg=(a:ℤ)) (bankB : m remReg=(b:ℤ))
    (heapA : 259 ≤ a) (heapB : 259 ≤ b)
    (sepA : a+(binaryDigits modulus.natAbs).length ≤ start)
    (sepB : b+(binaryDigits residue.natAbs).length ≤ start)
    (disjoint : a+(binaryDigits modulus.natAbs).length ≤ b ∨ b+(binaryDigits residue.natAbs).length ≤ a)
    (encoded : ReadRemaining m start ((modulus:ℤ)::(residue:ℤ)::tail)) (safe : StoreBound B m) :
    let wa := (binaryDigits modulus.natAbs).length
    let wb := (binaryDigits residue.natAbs).length
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+23,out⟩ (6*wa+6*wb+13) B ∧
      out modulusWidth=(wa:ℤ) ∧ out wordWidth=(wb:ℤ) ∧
      ReadRemaining out (start+4+wa+wb) tail ∧
      (∀ j, j < wa → out (a+j)=((binaryDigits modulus.natAbs).getD j 0:ℤ)) ∧
      (∀ j, j < wb → out (b+j)=((binaryDigits residue.natAbs).getD j 0:ℤ)) ∧
      (∀ j, ¬ReadControl j → j≠modulusWidth → (j<a ∨ a+wa≤j) → (j<b ∨ b+wb≤j) → out j=m j) := by
  let wa := (binaryDigits modulus.natAbs).length
  let wb := (binaryDigits residue.natAbs).length
  obtain ⟨z,first,cursor,width,modDigits,modFrame,suffix⟩ :=
    read_integer_run P entry modReg start a B modulus.natAbs (residue::tail) m loc.modulus
      regA regAhi heapA encoded.cursor bankA sepA (signed_read_bound encoded safe) (skipFirstSign encoded.data) safe
  let s := Function.update z modulusWidth (wa:ℤ)
  have saved : BoundedPath P ⟨entry+11,z⟩ ⟨entry+12,s⟩ 1 B := by
    apply registerWrite_path loc.recordWidth (x:=(wa:ℤ)) (y:=0)
    · exact congrArg some width
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final first
    · exact width ▸ boundedPath_final first wordWidth
  have sBank : s remReg=(b:ℤ) := by
    rw [show s remReg=z remReg by simp [s,Function.update_of_ne (by change remReg≠212;omega : remReg≠modulusWidth)]]
    exact (modFrame _ (readControl_bank regB (by omega)) (.inl (by omega))).trans bankB
  have sRemain : ReadRemaining s (start+2+wa) ((residue:ℤ)::tail) := by
    refine ⟨?_,?_,?_⟩
    · have h : start+3+wa=start+2+wa+1 := by omega
      rw [show s sourceCursor=z sourceCursor by simp [s,sourceCursor,modulusWidth]]
      rw [←h]
      exact cursor
    · have unchanged : z sourceEnd=m sourceEnd :=
        modFrame _ (by simp [ReadControl,wordControl,sourceEnd,sourceCursor,wordWidth,wordSrc,wordDst,wordLeft])
          (.inl (by change 201 < a; omega))
      rw [show s sourceEnd=z sourceEnd by simp [s,sourceEnd,modulusWidth],unchanged,encoded.finish]
      simp only [payload,List.flatMap_cons,List.length_append,signed_width]
      push_cast
      dsimp [wa]
      omega
    · intro j lo hi
      rw [show s (start+2+wa+j) = z (start+2+wa+j) by
        simp [s,Function.update_of_ne (by change start+2+wa+j≠212;omega : start+2+wa+j≠modulusWidth)]]
      exact suffix j lo hi
  obtain ⟨out,second,lastCursor,lastWidth,remDigits,remFrame,lastSuffix⟩ :=
    read_integer_run P (entry+12) remReg (start+2+wa) b B residue.natAbs tail s loc.residue
      regB (by omega) heapB sRemain.cursor sBank (by omega) (signed_read_bound sRemain (boundedPath_final saved))
      (skipFirstSign sRemain.data) (boundedPath_final saved)
  have final : entry+12+11=entry+23 := by omega
  rw [final] at second
  have sameStart : start+2+wa+2+wb=start+4+wa+wb := by omega
  have unchangedEnd : out sourceEnd=s sourceEnd :=
    remFrame _ (by simp [ReadControl,wordControl,sourceEnd,sourceCursor,wordWidth,wordSrc,wordDst,wordLeft])
      (.inl (by change 201 < b; omega))
  refine ⟨out,boundedPath_mono (boundedPath_trans (boundedPath_trans first saved) second)
    (by change (6*wa+6+1)+(6*wb+6)≤6*wa+6*wb+13; omega),?_,lastWidth,?_,?_,remDigits,?_⟩
  · change out modulusWidth=(wa:ℤ)
    rw [remFrame _ (readControl_bank (by decide) (by decide)) (.inl (by change 212 < b; omega))]
    simp [s]
  · rw [←sameStart]
    have cursorAt : start+2+wa+3+(binaryDigits residue.natAbs).length=(start+2+wa+2+wb)+1 := by
      dsimp [wb]
      omega
    rw [cursorAt] at lastCursor
    refine ⟨lastCursor,?_,lastSuffix⟩
    rw [unchangedEnd,sRemain.finish]
    simp only [payload,List.flatMap_cons,List.length_append,signed_width]
    push_cast
    dsimp [wb]
    omega
  · intro j jHi
    have jLarge : 249 ≤ a+j := by omega
    have outside : a+j < b ∨ b+wb≤a+j := by
      rcases disjoint with h|h <;> first | exact .inl (by omega) | exact .inr (by omega)
    rw [remFrame _ (readControl_below jLarge) outside]
    rw [show s (a+j)=z (a+j) by
      simp [s,Function.update_of_ne (by change a+j≠212;omega : a+j≠modulusWidth)]]
    exact modDigits j jHi
  · intro j noCtrl notWidth a' b'
    exact (remFrame _ noCtrl b').trans ((Function.update_of_ne notWidth _ _).trans (modFrame _ noCtrl a'))

end Ch3.SignedArithmetic
