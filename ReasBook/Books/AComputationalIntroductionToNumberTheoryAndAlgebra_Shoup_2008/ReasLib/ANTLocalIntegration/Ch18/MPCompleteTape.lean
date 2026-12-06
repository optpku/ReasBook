/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundBack
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarAdapter
import Mathlib.Tactic
@[expose] public section
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Handoff
namespace ANTLocal.Ch18.MPReal

def padded (size : ℕ) (xs : Program) := xs ++ List.replicate (size-xs.length) (det .halt)
private theorem split_pad {P xs tail : Program} {e n : ℕ} (site : Placed P e (padded n xs++tail))
    (h : xs.length≤n) : Placed P e xs ∧ Placed P (e+n) tail := by
  obtain ⟨one,two⟩:=placed_append site
  have pl : (padded n xs).length=n:=by simp [padded]; omega
  exact ⟨(placed_append one).1,pl ▸ two⟩

def fullTape : Program :=
  padded 31 (bootCode) ++
  padded 33 (initPortsCode) ++
  padded 16 (sampleCode) ++
  padded 32 (rowStage projectionPort 80 112) ++
  padded 32 (rawFilter) ++
  padded 32 (reverseCode) ++
  padded 848 (scalarPrepareCode 176 1024) ++
  padded 512 (bankCode 1024 1536 MPScalar.scalarProgram) ++
  padded 5 (controlCode productWidths) ++
  padded 19 (arrStage zerosRight 1541 1560) ++
  padded 20 (arrStage copyRight 1560 1580) ++
  padded 20 (arrStage reverseLeft 1580 1600) ++
  padded 40 (rowStage productPort 1600 1640) ++
  padded 20 (arrStage saveCandidate 1640 1660) ++
  padded 30 (rowStage pairingPort 1660 1690) ++
  padded 30 (testCode) ++
  padded 20 (arrStage emitCandidate 1720 1740) ++
  padded 20 (finalCode) ++
  retryCode

structure placements (P : Program) : Prop where
  boot : Placed P 0 bootCode
  setup : Placed P 31 initPortsCode
  first : frontPlacement P
  scalarIn : Placed P 176 (scalarPrepareCode 176 1024)
  scalarRun : Placed P 1024 (bankCode 1024 1536 MPScalar.scalarProgram)
  last : backPlacement P

private theorem sz0 : (bootCode).length≤31 := by decide
private theorem sz1 : (initPortsCode).length≤33 := by decide
private theorem sz2 : (sampleCode).length≤16 := by decide
private theorem sz3 : (rowStage projectionPort 80 112).length≤32 := by decide
private theorem sz4 : (rawFilter).length≤32 := by decide
private theorem sz5 : (reverseCode).length≤32 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem sz6 : (scalarPrepareCode 176 1024).length≤848 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem sz7 : (bankCode 1024 1536 MPScalar.scalarProgram).length≤512 := by decide
private theorem sz8 : (controlCode productWidths).length≤5 := by decide
private theorem sz9 : (arrStage zerosRight 1541 1560).length≤19 := by decide
private theorem sz10 : (arrStage copyRight 1560 1580).length≤20 := by decide
private theorem sz11 : (arrStage reverseLeft 1580 1600).length≤20 := by decide
private theorem sz12 : (rowStage productPort 1600 1640).length≤40 := by decide
private theorem sz13 : (arrStage saveCandidate 1640 1660).length≤20 := by decide
private theorem sz14 : (rowStage pairingPort 1660 1690).length≤30 := by decide
private theorem sz15 : (testCode).length≤30 := by decide
private theorem sz16 : (arrStage emitCandidate 1720 1740).length≤20 := by decide
private theorem sz17 : (finalCode).length≤20 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem arrange_sites {P : Program} (h : Placed P 0 fullTape) : placements P := by
  unfold fullTape at h
  obtain ⟨s0,h⟩:=split_pad h sz0
  obtain ⟨s1,h⟩:=split_pad h sz1
  obtain ⟨s2,h⟩:=split_pad h sz2
  obtain ⟨s3,h⟩:=split_pad h sz3
  obtain ⟨s4,h⟩:=split_pad h sz4
  obtain ⟨s5,h⟩:=split_pad h sz5
  obtain ⟨s6,h⟩:=split_pad h sz6
  obtain ⟨s7,h⟩:=split_pad h sz7
  obtain ⟨s8,h⟩:=split_pad h sz8
  obtain ⟨s9,h⟩:=split_pad h sz9
  obtain ⟨s10,h⟩:=split_pad h sz10
  obtain ⟨s11,h⟩:=split_pad h sz11
  obtain ⟨s12,h⟩:=split_pad h sz12
  obtain ⟨s13,h⟩:=split_pad h sz13
  obtain ⟨s14,h⟩:=split_pad h sz14
  obtain ⟨s15,h⟩:=split_pad h sz15
  obtain ⟨s16,h⟩:=split_pad h sz16
  obtain ⟨s17,h⟩:=split_pad h sz17
  exact ⟨s0,s1,⟨s2,s3,s4,s5⟩,s6,s7,⟨s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,h⟩⟩
theorem full_sites : placements fullTape := arrange_sites (fun i _ ↦ by rw [Nat.zero_add])

private theorem padded_safe {xs : Program} (n : ℕ) (safe : xs.all (writesBelow 512)=true) :
    (padded n xs).all (writesBelow 512)=true := by simp [padded,safe,List.all_eq_true,det,writesBelow]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Replay the finite static register-destination check in the kernel. -/
theorem full_safe : fullTape.all (writesBelow 512)=true := by
  unfold fullTape
  simp only [List.all_append,Bool.and_eq_true]
  repeat' constructor
  all_goals first | apply padded_safe; decide | decide
end ANTLocal.Ch18.MPReal
