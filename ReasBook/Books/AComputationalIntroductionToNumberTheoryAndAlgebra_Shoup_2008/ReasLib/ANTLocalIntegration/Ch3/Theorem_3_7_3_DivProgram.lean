/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivSelect
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

def divCore := seq bootPair (seq (controlTape pointerWrites) (seq pairBlock
  (seq (controlTape mulSetup) (seq startDivision (seq relocateInputs (seq divCompare (seq chooseDivision finishQR)))))))

theorem divCore_accurate : accurate divCore :=
  accurate_seq (fun _ => rfl) (accurate_seq (fun _ => rfl) (accurate_seq (fun _ => rfl)
    (accurate_seq (fun _ => rfl) (accurate_seq (fun _ => rfl) (accurate_seq (fun _ => rfl)
      (accurate_seq (fun _ => rfl) (accurate_seq
        (accurate_twoWay (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2200000 in
theorem divCore_run (P : Program) (pc B : ℕ) (a b : ℤ) (nonzero : b≠0)
    (loc : Occurs P pc divCore) (room : serialOffset (pairLength a b)+pairLength a b+1 ≤ B) :
    ∃ z, BoundedPath P ⟨pc,inputMemory [a,b]⟩ ⟨pc+divCore.length,z⟩ (divCoreTime a b) B ∧ DivisionWords a b z := by
  let n := pairLength a b
  have space : 300+15*n ≤ B := by change serialOffset n+n+1 ≤ B at room;dsimp [serialOffset] at room;omega
  have small : divBank n 15 ≤ B := by dsimp [divBank];omega
  obtain ⟨boot,rest⟩ := occurs_seq (a:=bootPair) loc rfl
  obtain ⟨prepare,rest⟩ := occurs_seq (a:=controlTape pointerWrites) rest rfl
  obtain ⟨readBoth,rest⟩ := occurs_seq (a:=pairBlock) rest rfl
  obtain ⟨width,rest⟩ := occurs_seq (a:=controlTape mulSetup) rest rfl
  obtain ⟨addresses,rest⟩ := occurs_seq (a:=startDivision) rest rfl
  obtain ⟨moveBanks,rest⟩ := occurs_seq (a:=relocateInputs) rest rfl
  obtain ⟨comparator,rest⟩ := occurs_seq (a:=divCompare) rest rfl
  obtain ⟨divide,finish⟩ := occurs_seq (a:=chooseDivision) rest rfl
  obtain ⟨u,bp,input,first⟩ := bootPair_run P pc B a b boot room
  obtain ⟨v,pp,live,ptrs,sa⟩ := pointers_run P (pc+60) B u [a,b] prepare (bound_at_end bp) input
    (by change 300+2*n ≤ B;omega)
  obtain ⟨w,rp,data⟩ := readPrepared_run P (pc+60+4) B a b v readBoth live (bound_at_end pp) ptrs (sa.trans first)
  obtain ⟨j,sp,layout⟩ := mulSetup_run P (pc+60+4+23) B a b w width data (bound_at_end rp) (by change 300+4*n ≤ B;omega)
  obtain ⟨s,ap,regs,mags⟩ := startDivision_run P (pc+92) B a b j addresses layout (bound_at_end sp) small
  obtain ⟨t,tp,read⟩ := relocateInputs_run P (pc+106) B a b s moveBanks regs mags (bound_at_end ap) space
  obtain ⟨c,cp,compared⟩ := divCompare_run P (pc+133) B a b t comparator read (bound_at_end tp) small
  obtain ⟨f,fp,positive⟩ := chooseDivision_run P (pc+151) B a b c divide compared (Int.natAbs_pos.mpr nonzero) (bound_at_end cp) small
  obtain ⟨z,zp,out⟩ := finishQR_run P (pc+151+chooseDivision.length) B a b f finish positive (bound_at_end fp)
  have full := boundedPath_trans bp (boundedPath_trans pp (boundedPath_trans rp (boundedPath_trans sp
    (boundedPath_trans ap (boundedPath_trans tp (boundedPath_trans cp (boundedPath_trans fp zp)))))))
  have eq : pc+divCore.length=pc+151+chooseDivision.length+4 := by
    change pc+(60+(4+(23+(5+(14+(27+(18+(chooseDivision.length+4))))))))=_
    omega
  rw [eq]
  refine ⟨z,boundedPath_mono full ?_,out⟩
  have bound := bootTicks_linear [a,b]
  change bootTicks [a,b] ≤ 14*n+17 at bound
  have len := pair_length a b
  change n=_ at len
  change bootTicks _+3+(4+(6*_+6*_+13+(5+(14+(12+90*n+(4+15*n+(13+6*n+divRoundTime a b+4))))))) ≤ 300*(n+1)+divRoundTime a b
  omega
end Ch3.SignedArithmetic
