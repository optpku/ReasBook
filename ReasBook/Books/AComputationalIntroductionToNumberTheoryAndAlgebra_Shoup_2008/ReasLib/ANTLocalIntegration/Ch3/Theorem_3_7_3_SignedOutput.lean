/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedInput

@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4 ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication
open CRT.BinaryMerge

def signed (negative : Bool) (x : ℕ) : ℤ := if negative then -(x:ℤ) else (x:ℤ)

/-- Canonical zero has the single digit zero. Keep its sign zero even on the
negative branch of a signed operation. -/
def signPatch (negative : Bool) : Block :=
  ⟨3,fun pc => ([.branch .ne (reg 2) (imm 1) (pc+2),.branch .eq (reg 3) (imm 0) (pc+3),
    .arithmetic .add (imm (if negative then 1 else 0)) (imm 0) (.direct 1)] : Program).map
      ANTLocal.RandomIntRAM.Instr.deterministic⟩
def signedOutput (source width : ℕ) (negative : Bool) := seq (serializeResult source width) (signPatch negative)

private theorem serial_shape (negative : Bool) (x : ℕ) :
    serialize [signed negative x]=
      1::(if negative && (x != 0) then 1 else 0)::((binaryDigits x).length:ℤ)::
        (binaryDigits x).map Int.ofNat := by
  cases negative <;> by_cases z : x=0 <;> simp [serialize,serializeInteger,signed,z] <;> omega

private theorem patch_output {m : Memory} (negative : Bool) (x : ℕ) (matched : outputMatches m [(x:ℤ)]) :
    outputMatches (Function.update m 1 (if negative && (x != 0) then 1 else 0)) [signed negative x] := by
  intro i hi
  rw [serial_shape] at hi ⊢
  have unsigned : serialize [(x:ℤ)] =
      1::0::((binaryDigits x).length:ℤ)::(binaryDigits x).map Int.ofNat := by simp [serialize,serializeInteger]
  cases i with
  | zero =>
    have h := matched 0 (by rw [unsigned];simp)
    simpa [unsigned] using h
  | succ i =>
    cases i with
    | zero => simp
    | succ j =>
      have h := matched (j+2) (by rw [unsigned];simpa using hi)
      simpa [unsigned] using h

private theorem signPatch_run (P : Program) (pc B x : ℕ) (negative : Bool) (m : Memory)
    (atCode : Occurs P pc (signPatch negative)) (matched : outputMatches m [(x:ℤ)])
    (safe : StoreBound B m) (bpos : 0<B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+3,out⟩ 3 B ∧ outputMatches out [signed negative x] := by
  have testWidth : P.getD pc .halt = .branch .ne (reg 2) (imm 1) (pc+2) := atCode ⟨0,by change 0<3;decide⟩
  have testDigit : P.getD (pc+1) .halt = .branch .eq (reg 3) (imm 0) (pc+3) := atCode ⟨1,by change 1<3;decide⟩
  have setSign : P.getD (pc+2) .halt = .arithmetic .add (imm (if negative then 1 else 0)) (imm 0) (.direct 1) :=
    atCode ⟨2,by change 2<3;decide⟩
  have shape : serialize [(x:ℤ)] =
      1::0::((binaryDigits x).length:ℤ)::(binaryDigits x).map Int.ofNat := by simp [serialize,serializeInteger]
  have ne : 0<(binaryDigits x).length := by
    have len := binaryDigits_length_eq_bitLength (x:ℤ)
    simpa only [Int.natAbs_natCast] using (show 0<(binaryDigits (x:ℤ).natAbs).length by rw [len];unfold bitLength;omega)
  have width : m 2=((binaryDigits x).length:ℤ) := by simpa [shape] using matched 2 (by rw [shape];simp)
  have digit : m 3=(((x/2^0)%2:ℕ):ℤ) := by
    have h := matched 3 (by rw [shape];simp;omega)
    rw [shape] at h
    change m 3=((binaryDigits x).map Int.ofNat).getD 0 0 at h
    have b := ANT.Ch4.AdaptiveDivision.binaryDigits_at x 0
    rw [←b]
    simpa [List.getD,List.getElem?_map,List.getElem?_eq_getElem ne] using h
  have oldSign : m 1=0 := by simpa [shape] using matched 1 (by rw [shape];simp)
  let sign : ℤ := if negative then 1 else 0
  let z := Function.update m 1 sign
  have written : BoundedPath P ⟨pc+2,m⟩ ⟨pc+3,z⟩ 1 B := by
    refine bounded_tick ?_ safe ?_
    · rw [step,setSign];simp [ANTLocal.IntRAM.read,arithmetic,address,z,sign]
    · intro j
      by_cases h : j=1
      · subst j;cases negative <;> simp [z,sign] <;> omega
      · simpa [z,h] using safe j
  have finish (hx : x≠0) (path : BoundedPath P ⟨pc,m⟩ ⟨pc+2,m⟩ 2 B) :
      ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+3,out⟩ 3 B ∧ outputMatches out [signed negative x] :=
    ⟨z,boundedPath_trans path written,by simpa [z,sign,hx] using patch_output negative x matched⟩
  by_cases one : (binaryDigits x).length=1
  · have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := unchangedStep (by
      rw [step,testWidth];simp [ANTLocal.IntRAM.read,comparison,width,one]) safe
    by_cases zero : x=0
    · have second : BoundedPath P ⟨pc+1,m⟩ ⟨pc+3,m⟩ 1 B := unchangedStep (by
        rw [step,testDigit];simp [ANTLocal.IntRAM.read,comparison,digit,zero]) safe
      exact ⟨m,boundedPath_mono (boundedPath_trans first second) (by decide),by simpa [signed,zero] using matched⟩
    · have size : x.size≤1 := by rw [ANT.Ch4.AdaptiveDivision.binaryDigits_width] at one;omega
      have tiny := Nat.size_le.mp size
      have hx : x=1 := by norm_num at tiny;omega
      have second : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,m⟩ 1 B := unchangedStep (by
        rw [step,testDigit];simp [ANTLocal.IntRAM.read,comparison,digit,hx]) safe
      exact finish zero (boundedPath_trans first second)
  · have nx : x≠0 := fun h => one (by simp [h,binaryDigits])
    have first : BoundedPath P ⟨pc,m⟩ ⟨pc+2,m⟩ 1 B := unchangedStep (by
      rw [step,testWidth];simp [ANTLocal.IntRAM.read,comparison,width,one]) safe
    exact finish nx (boundedPath_mono first (by decide))

/-- A real bounded execution that canonicalizes the padded word, applies its sign,
and emits the signed integer in the IntRAM output format. -/
theorem signedOutput_run (P : Program) (pc source width addr w x B : ℕ) (m : Memory) (negative : Bool)
    (atCode : Occurs P pc (signedOutput source width negative))
    (registers : source≠ANT.Ch4.AdaptiveDivision.scanWidth) (big : 64≤addr) (room : addr+w≤B)
    (fit : x.size+2≤w) (word : InverseWord m source addr w (x:ℤ))
    (size : m width=(w:ℤ)) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+28,out⟩ (19+11*w) B ∧ outputMatches out [signed negative x] := by
  obtain ⟨emit,patch⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq (a:=serializeResult source width) (b:=signPatch negative) atCode rfl
  obtain ⟨u,first,result⟩ := serializeResult_run P pc source width addr w x B m emit registers big room fit word size safe
  obtain ⟨z,last,output⟩ := signPatch_run P (pc+25) B x negative u patch result (bound_at_end first) (by omega)
  exact ⟨z,boundedPath_mono (boundedPath_trans first last) (by omega),output⟩
end Ch3.SignedArithmetic
