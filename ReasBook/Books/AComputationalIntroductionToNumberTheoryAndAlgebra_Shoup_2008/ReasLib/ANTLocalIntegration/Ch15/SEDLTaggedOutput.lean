/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLControl
import Mathlib.Tactic

/-! Tagged SEDL outputs on the signed binary tape, including a zero exponent. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLOutput
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety CRT.BitRAM
open ANT.Ch4.AdaptiveDivision (traceCopy_run outputCopyInstructions)
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLElim.Control

def failureWrites : List Cmd := [put 0 1,put 1 0,put 2 1,put 3 0]
def failureCode : Program := tape failureWrites ++ [.halt]

theorem failure_run {P : Program} {pc B : ℕ} {m : Memory} (loc : Placed P pc failureCode)
    (positive : 0<B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+4,z⟩ 4 B ∧ outputMatches z [0] ∧ P.getD (pc+4) .halt=.halt := by
  have sites := placed_append (xs:=tape failureWrites) loc
  let z := eval failureWrites m
  have bound : Fits B failureWrites m := by simp [failureWrites,Fits,Cmd.value,put,Arg.read,Op.apply]; omega
  refine ⟨z,execute P pc B m failureWrites sites.1 bound safe,?_,sites.2 0 (by decide)⟩
  intro i hi
  have small : i<4 := by simpa [serialize,serializeInteger,binaryDigits] using hi
  interval_cases i <;> norm_num [z,failureWrites,eval,Cmd.apply,Cmd.value,put,Arg.read,Op.apply,
    serialize,serializeInteger,binaryDigits]

def stagePair : List Cmd := [offset 2 1 6,put 0 3,offset 2 2 3]
def restorePair : List Cmd := [offset 2 0 3,cp 1 2,put 1 6]
def pairHead : List Cmd := [offset 1 5 (-6),put 0 2,put 1 0,put 2 1,put 3 1,put 4 0]

/-- Move the already serialized single exponent to a disjoint band, then to
cell six. The control registers 0,1,2 remain below both copy destinations. -/
def tagCode (pc : ℕ) : Program :=
  tape stagePair ++ (outputCopyInstructions (pc+3) ++ (tape restorePair ++
    (outputCopyInstructions (pc+11) ++ (tape pairHead ++ [.halt]))))

private theorem keep_high (cs : List Cmd) (m : Memory) (i bound : ℕ)
    (lo : bound ≤ i) (writes : ∀ c ∈ cs,c.dst<bound) : eval cs m i=m i :=
  frame cs m i (fun c hc => by have := writes c hc; omega)

theorem tag_single_output {P : Program} {pc e B : ℕ} {m : Memory}
    (loc : Placed P pc (tagCode pc)) (single : outputMatches m [(e : ℤ)])
    (room : 6+2*(binaryDigits e).length≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+22,z⟩ (14+10*(binaryDigits e).length) B ∧
      outputMatches z [1,(e:ℤ)] ∧ P.getD (pc+22) .halt=.halt := by
  let n := (binaryDigits e).length
  have repr : serialize [(e : ℤ)] = [1,0,(n:ℤ)] ++ (binaryDigits e).map Int.ofNat := by
    simp [serialize,serializeInteger,n]
  have wide : 0<n := by rw [show n=max 1 e.size from ANT.Ch4.AdaptiveDivision.binaryDigits_width e]; omega
  have size := single 2 (by rw [repr]; simp)
  change m 2=(n:ℤ) at size
  have digits (j : ℕ) (hj : j<n) : m (3+j)=((binaryDigits e).getD j 0 : ℤ) := by
    have h := single (3+j) (by rw [repr]; simp [n] at *; omega)
    rw [repr] at h
    have after : ([1,0,(n:ℤ)] : List ℤ).length ≤ 3+j := by simp
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right after] at h
    simpa [List.getD_eq_getElem?_getD,List.getElem?_map, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (show j < (binaryDigits e).length from hj)] using h
  have one := placed_append (xs:=tape stagePair) loc
  have two := placed_append (xs:=outputCopyInstructions (pc+3)) one.2
  have three := placed_append (xs:=tape restorePair) two.2
  have four := placed_append (xs:=outputCopyInstructions (pc+11)) three.2
  have five := placed_append (xs:=tape pairHead) four.2
  let a := eval stagePair m
  have room' : 6+2*n≤B := room
  have stageFits : Fits B stagePair m := by
    simp [stagePair,Fits,Cmd.apply,Cmd.value,offset,put,Arg.read,Op.apply,size]
    change n+6≤B ∧ 3≤B ∧ n+3≤B
    omega
  have init := execute P pc B m stagePair one.1 stageFits safe
  have setup : a 0=(3:ℤ) ∧ a 1=((6+n:ℕ):ℤ) ∧ a 2=((3+n:ℕ):ℤ) := by
    simp [a,stagePair,eval,Cmd.apply,Cmd.value,offset,put,Arg.read,Op.apply,size,add_comm]
  have old (j : ℕ) : a (3+j)=m (3+j) := by
    apply keep_high _ _ _ 3 (by omega)
    intro c hc
    simp only [stagePair,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> decide
  obtain ⟨b,cp1,end1,stash,keep1⟩ := traceCopy_run P (pc+3) 3 (6+n) n
    (fun j => ((binaryDigits e).getD j 0 : ℤ)) a two.1 (by decide) (by omega) (.inr (by omega))
    setup.1 setup.2.1 setup.2.2 (fun j hj => (old j).trans (digits j hj)) B (boundedPath_final init)
    (by omega) (by omega)
  have oldEnd : b 2=((3+n:ℕ):ℤ) := (keep1 _ (by decide) (.inl (by omega))).trans setup.2.2
  let c := eval restorePair b
  have restFits : Fits B restorePair b := by
    simp [restorePair,Fits,Cmd.apply,Cmd.value,offset,cp,put,Arg.read,Op.apply,oldEnd,end1]
    omega
  have rd := execute P (pc+8) B b restorePair three.1 restFits (boundedPath_final cp1)
  have ctrl : c 0=((6+n:ℕ):ℤ) ∧ c 1=(6:ℤ) ∧ c 2=((6+n+n:ℕ):ℤ) := by
    simp [c,restorePair,eval,Cmd.apply,Cmd.value,offset,cp,put,Arg.read,Op.apply,oldEnd,end1]
    omega
  have before (j : ℕ) : c (6+n+j)=b (6+n+j) := by
    apply keep_high _ _ _ 3 (by omega)
    intro cmd mem
    simp only [restorePair,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> decide
  obtain ⟨v,cp2,end2,bits,_⟩ := traceCopy_run P (pc+11) (6+n) 6 n
    (fun j => ((binaryDigits e).getD j 0 : ℤ)) c four.1 (by omega) (by decide) (.inl (by omega))
    ctrl.1 ctrl.2.1 ctrl.2.2 (fun j hj => (before j).trans (stash j hj)) B (boundedPath_final rd)
    (by omega) (by omega)
  let out := eval pairHead v
  have headers : Fits B pairHead v := by
    simp [pairHead,Fits,Cmd.value,offset,put,Arg.read,Op.apply,end2]
    omega
  have finish := execute P (pc+16) B v pairHead five.1 headers (boundedPath_final cp2)
  have all := boundedPath_trans init (boundedPath_trans cp1 (boundedPath_trans rd (boundedPath_trans cp2 finish)))
  refine ⟨out,boundedPath_mono all (by dsimp [stagePair,restorePair,pairHead,n]; omega),?_,five.2 0 (by decide)⟩
  have written : serialize [1,(e:ℤ)]=[2,0,1,1,0,(n:ℤ)] ++ (binaryDigits e).map Int.ofNat := by
    simp [serialize,serializeInteger,binaryDigits,n]
  intro i hi
  rw [written] at hi ⊢
  by_cases low : i<6
  · interval_cases i <;> simp [out,pairHead,eval,Cmd.apply,Cmd.value,offset,put,Arg.read,Op.apply,end2]
  · have count : i<6+n := by simp [n] at hi ⊢; omega
    have ix : 6+(i-6)=i := by omega
    have digit := bits (i-6) (by omega)
    rw [ix] at digit
    have untouched : out i=v i := by
      apply keep_high _ _ _ 6 (by omega)
      intro cmd mem
      simp only [pairHead,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [untouched,digit]
    have after : ([2,0,1,1,0,(n:ℤ)] : List ℤ).length ≤ i := by change 6 ≤ i; omega
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right after]
    change _ = ((binaryDigits e).map Int.ofNat)[i-6]?.getD 0
    simp only [List.getElem?_map,List.getElem?_eq_getElem (show i-6<(binaryDigits e).length by omega),
      Option.map_some,Option.getD_some]
    rfl

def successCode (pc : ℕ) : Program :=
  ANTLocal.RandomIntRAM.deterministicCode ((CRT.BinaryMerge.serializeResult 182 186).emit pc) ++ tagCode (pc+25)

set_option maxRecDepth 5000 in
/-- Serialize a natural result directly from its binary RAM word, append the
success tag and halt. The scalar encoder supplies one zero digit when e=0. -/
theorem success_run {P : Program} {pc a w e B : ℕ} {m : Memory}
    (loc : Placed P pc (successCode pc)) (addr : m 182=(a:ℤ)) (width : m 186=((2*w:ℕ):ℤ))
    (word : NaturalWord m a (2*w) e) (large : 64≤a) (size : e.size+2≤2*w)
    (room : a+2*w≤B) (tagRoom : 6+4*w≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+47,z⟩ (30+42*w) B ∧ outputMatches z [1,(e:ℤ)] ∧ P.getD (pc+47) .halt=.halt := by
  let code := CRT.BinaryMerge.serializeResult 182 186
  have split := placed_append (xs:=ANTLocal.RandomIntRAM.deterministicCode (code.emit pc)) loc
  have tapeLen : (ANTLocal.RandomIntRAM.deterministicCode (code.emit pc)).length=25 := by rfl
  have end_ := split.2
  rw [tapeLen] at end_
  have occ : ANT.Ch4.TwoSquaresMachine.Timing.Occurs P pc code := fun i =>
    split.1 i.val (by rw [tapeLen]; exact i.isLt)
  obtain ⟨a',first,data⟩ := CRT.BinaryMerge.serializeResult_run P pc 182 186 a (2*w) e B m occ
    (by decide) large room size (word.as_inverseWord addr) width safe
  have digits := ANT.Ch4.AdaptiveDivision.binaryDigits_width e
  have len : (binaryDigits e).length≤2*w := by omega
  obtain ⟨z,ran,out,halt⟩ := tag_single_output end_ data (by omega) (boundedPath_final first)
  exact ⟨z,boundedPath_mono (boundedPath_trans first ran) (by omega),out,halt⟩

end ANTLocal.Ch15.SEDLOutput
