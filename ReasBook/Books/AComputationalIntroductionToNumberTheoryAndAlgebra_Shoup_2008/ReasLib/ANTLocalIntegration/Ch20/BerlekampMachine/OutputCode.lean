/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Factors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Boot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SlotFrame

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation
open EDFMachine

abbrev packedCursor := 213
abbrev packedDst := 214
abbrev packedSrc := 215
abbrev archiveReg := 216
abbrev archiveCursor := 217
abbrev widthCursor := 218
abbrev firstWidth := 219

def archiveBase (c : ℕ) : ℕ := 10008+2*c

def packInit : List NatCommand :=
  [.constant packedCursor 0,.constant packedDst 0,.copy packedSrc poolReg,
   .constant archiveReg 10008,.add archiveReg archiveReg totalReg,
   .add archiveReg archiveReg totalReg,.copy archiveCursor archiveReg,
   .constant widthCursor 10000]

def packPorts : List NatCommand :=
  [.copy moveSrc packedSrc,.copy moveDst packedDst,.load moveCount widthCursor,
   .store archiveCursor moveCount]

def packAdvance : List NatCommand :=
  [.copy packedDst moveDst,.add packedSrc packedSrc strideReg,
   .add archiveCursor archiveCursor ctlOne,.add widthCursor widthCursor ctlOne,
   .add packedCursor packedCursor ctlOne]

def packLoop (entry : ℕ) : Program :=
  [det (.branchNatEq packedCursor totalReg (entry+17) (entry+1))] ++
    controlCode packPorts ++ deterministic (moveCode (entry+5)) ++
    controlCode packAdvance ++ [det (.jump entry)]

def packArchive : List NatCommand :=
  [.load firstWidth archiveReg,.store archiveCursor ctlZero,
   .add archiveCursor archiveCursor ctlOne,.store archiveCursor firstWidth,
   .add archiveCursor archiveCursor ctlOne,.store archiveCursor packedDst,
   .constant 0 4,.add 1 archiveReg ctlOne,.constant 2 1]

def archiveRead : List NatCommand := [.load 3 1]

def scatterWrites : List NatCommand :=
  [.store 0 3,.add 0 0 2,.store 0 2,.add 0 0 2,.add 1 1 2]

def scatterLoop (entry : ℕ) : Program :=
  controlCode archiveRead ++ [det (.branchNatLt 3 2 (entry+8) (entry+2))] ++
     controlCode scatterWrites ++ [det (.jump entry)]

def scatterTail : List NatCommand :=
  [.sub 0 0 2,.sub 0 0 2,.add 1 1 2,.load 2 1,.constant 3 1,.add 1 1 3,
    .load 1 1]

def finishCode (entry : ℕ) : Program :=
  controlCode packInit ++ packLoop (entry+8) ++ controlCode packArchive ++
    scatterLoop (entry+34) ++ controlCode scatterTail ++ [det .halt]

theorem finishCode_length (entry : ℕ) : (finishCode entry).length=50 := rfl

noncomputable def fieldPrefix {F : Type*} [Field F] (ps : List F[X]) (i : ℕ) : List F :=
  ((ps.take i).map polynomialCoefficients).flatten

theorem fieldPrefix_succ {F : Type*} [Field F] (ps : List F[X]) {i : ℕ} (hi : i < ps.length) :
    fieldPrefix ps (i+1)=fieldPrefix ps i ++ polynomialCoefficients ps[i] := by
  unfold fieldPrefix
  rw [List.take_succ_eq_append_getElem hi,List.map_append,List.flatten_append]
  simp

theorem fieldPrefix_length {F : Type*} [Field F] (ps : List F[X]) (i : ℕ) :
    (fieldPrefix ps i).length ≤ ((ps.map polynomialCoefficients).flatten).length := by
  have h : ((ps.take i).map polynomialCoefficients).flatten ++
      ((ps.drop i).map polynomialCoefficients).flatten = (ps.map polynomialCoefficients).flatten := by
    rw [←List.flatten_append,←List.map_append,List.take_append_drop]
  unfold fieldPrefix
  rw [←h,List.length_append]
  omega

theorem packed_length {F : Type*} [Field F] (ps : List F[X]) :
    ((ps.map polynomialCoefficients).flatten).length = (ps.map natDegree).sum+ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append]
    have width : (polynomialCoefficients p).length=p.natDegree+1 := by simp [polynomialCoefficients]
    rw [width,ih]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem packedBelowPool {F : Type*} [Field F] {f : F[X]} {ps : List F[X]} (a : BlockAgenda f ps) :
    ((ps.map polynomialCoefficients).flatten).length ≤ 128*(f.natDegree+1) := by
  rw [packed_length,a.totalDegree]
  have count := a.slotCount
  omega

end ANTLocal.Ch20.Berlekamp.B2Machine
end
