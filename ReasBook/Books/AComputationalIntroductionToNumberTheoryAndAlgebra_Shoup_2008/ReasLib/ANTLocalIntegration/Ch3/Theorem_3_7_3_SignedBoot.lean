/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedOutput
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4 ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO
open ANTLocal.RandomIntRAM (deterministicCode)

abbrev signA := 219
def setA (bit : ℤ) : Instruction := .arithmetic .add (imm bit) (imm 0) (.direct signA)
/-- Dispatch on the first sign before input boot reuses its cell as a cursor.
The two identical relocation routines rejoin with the sign in a private register. -/
def bootPairCode (e : ℕ) : Program :=
  [.branch .eq (reg 1) (imm 1) (e+31)] ++ bootCode (e+1) ++
    [setA 0,.branch .eq (imm 0) (imm 0) (e+60)] ++ bootCode (e+31) ++ [setA 1]
def bootPair : Block := ⟨60,fun e => (bootPairCode e).map ANTLocal.RandomIntRAM.Instr.deterministic⟩
private theorem bootPair_fetch {P : Program} {e : ℕ} (loc : Occurs P e bootPair) (j : ℕ) (hj : j<60) :
    P.getD (e+j) .halt=(bootPairCode e).getD j .halt := by
  have h := loc ⟨j,hj⟩
  simpa [bootPair,deterministicCode,List.map_map,Function.comp_def] using h

private theorem lookup_block (a b c : Program) (i : ℕ) (hi : i < b.length) :
    ((a++b)++c).getD (a.length+i) .halt=b.getD i .halt := by
  change ((a++b)++c)[a.length+i]?.getD _=b[i]?.getD _
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

set_option maxHeartbeats 1800000 in
private theorem bootPair_sites {P : Program} {e : ℕ} (loc : Occurs P e bootPair) :
    P.getD e .halt=.branch .eq (reg 1) (imm 1) (e+31) ∧
    BootLocated P (e+1) ∧ P.getD (e+29) .halt=setA 0 ∧
    P.getD (e+30) .halt=.branch .eq (imm 0) (imm 0) (e+60) ∧
    BootLocated P (e+31) ∧ P.getD (e+59) .halt=setA 1 := by
  refine ⟨bootPair_fetch loc 0 (by decide),?_,bootPair_fetch loc 29 (by decide),
    bootPair_fetch loc 30 (by decide),?_,bootPair_fetch loc 59 (by decide)⟩
  all_goals
    apply boot_located_of_fetch
    intro i hi
  · have h := bootPair_fetch loc (1+i) (by omega)
    rw [←Nat.add_assoc] at h
    refine h.trans ?_
    let a : Program := [.branch .eq (reg 1) (imm 1) (e+31)]
    let c : Program := [setA 0,.branch .eq (imm 0) (imm 0) (e+60)] ++ bootCode (e+31) ++ [setA 1]
    have q := lookup_block a (bootCode (e+1)) c i (by change i<28;exact hi)
    change ((a++bootCode (e+1))++c).getD (1+i) .halt=(bootCode (e+1)).getD i .halt at q
    simpa only [bootPairCode,a,c,List.append_assoc] using q
  · have h := bootPair_fetch loc (31+i) (by omega)
    rw [←Nat.add_assoc] at h
    refine h.trans ?_
    let a : Program := [.branch .eq (reg 1) (imm 1) (e+31)] ++ bootCode (e+1) ++
      [setA 0,.branch .eq (imm 0) (imm 0) (e+60)]
    exact lookup_block a (bootCode (e+31)) [setA 1] i (by change i<28;exact hi)

private theorem write_sign {P : Program} {pc B : ℕ} {m : Memory} {s : ℤ}
    (loc : P.getD pc .halt=setA s) (safe : StoreBound B m) (small : s.natAbs≤B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m signA s⟩ 1 B :=
  registerWrite_path loc (x:=s) (y:=0) rfl rfl (by simp [arithmetic]) rfl safe small

private theorem afterSign {xs : List ℤ} {m : Memory} (h : InputReady xs m) (v : ℤ) :
    InputReady xs (Function.update m signA v) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [sourceCursor,signA] using h.cursor
  · simpa [sourceEnd,signA] using h.finish
  · simpa [sourceSize,signA] using h.size
  · intro j lo hi
    rw [Function.update_of_ne (by dsimp [serialOffset,signA];omega)]
    exact h.image j lo hi
  · intro j lo hi
    rw [Function.update_of_ne (by dsimp [signA];omega)]
    exact h.zeroHeap j lo hi

theorem bootPair_run (P : Program) (e B : ℕ) (a b : ℤ) (loc : Occurs P e bootPair)
    (room : serialOffset (serialize [a,b]).length+(serialize [a,b]).length+1 ≤ B) :
    ∃ m, BoundedPath P ⟨e,inputMemory [a,b]⟩ ⟨e+60,m⟩ (bootTicks [a,b]+3) B ∧
      InputReady [a,b] m ∧ m signA=if a<0 then 1 else 0 := by
  obtain ⟨test,posBoot,posSign,go,negBoot,negSign⟩ := bootPair_sites loc
  have init : StoreBound B (inputMemory [a,b]) := canonicalStoreBound [a,b] B (by omega)
  have one : 1≤B := by omega
  have sign := inputMemory_pair_a_sign a b
  by_cases neg : a<0
  · have path : BoundedPath P ⟨e,inputMemory [a,b]⟩ ⟨e+31,inputMemory [a,b]⟩ 1 B :=
      unchangedStep (by rw [step,test];simp [ANTLocal.IntRAM.read,comparison,sign,neg]) init
    obtain ⟨m,p,ready⟩ := input_boot_run P (e+31) B [a,b] negBoot (by simp) room
    have set := write_sign negSign (bound_at_end p) (by simp;omega)
    exact ⟨_,boundedPath_mono (boundedPath_trans path (boundedPath_trans p set)) (by omega),
      afterSign ready _,by simp [neg]⟩
  · have path : BoundedPath P ⟨e,inputMemory [a,b]⟩ ⟨e+1,inputMemory [a,b]⟩ 1 B :=
      unchangedStep (by rw [step,test];simp [ANTLocal.IntRAM.read,comparison,sign,neg]) init
    obtain ⟨m,p,ready⟩ := input_boot_run P (e+1) B [a,b] posBoot (by simp) room
    have set := write_sign posSign (bound_at_end p) (by simp)
    let z := Function.update m signA (0:ℤ)
    have jump : BoundedPath P ⟨e+30,z⟩ ⟨e+60,z⟩ 1 B :=
      unchangedStep (by rw [step,go];simp [ANTLocal.IntRAM.read,comparison]) (bound_at_end set)
    exact ⟨_,boundedPath_mono (boundedPath_trans path (boundedPath_trans p (boundedPath_trans set jump))) (by omega),
      afterSign ready _,by simp [z,neg]⟩
end Ch3.SignedArithmetic
