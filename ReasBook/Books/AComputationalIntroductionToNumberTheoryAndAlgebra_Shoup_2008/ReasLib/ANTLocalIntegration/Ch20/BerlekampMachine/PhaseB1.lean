/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseArchive
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.DrawBasis
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Sampling
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_1
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

def b1Phase (resume : ℕ) : Program := archiveInput ++ bankCode 18 resume B1Machine.b1Code

structure SavedBasis {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (s : State F) (resume : ℕ) : Prop where
  pc : s.pc=resume
  live : s.status=.running
  fieldCard : s.naturals 7=Fintype.card F
  degreeWidth : s.naturals 9=f.natDegree+1
  archive : s.naturals 15=privateBase (f.natDegree+1)
  rank : s.naturals 4=r
  span : s.naturals 2=(basisFields g).length
  widths : ∀ i, (hi : i<r) → s.naturals (evenCell (i+3))=rowWidth g i
  supplied : ∀ i, i<f.natDegree+1 → s.fields (oddCell (privateBase (f.natDegree+1)+i))=f.coeff i
  generated : ∀ i (hi : i<(basisFields g).length), s.fields (evenCell i)=(basisFields g)[i]
  cost : s.fieldOps ≤ 32*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F))
  space : s.fieldSpace ≤ 68*(f.natDegree+1)^2
  matrix : privateBase (f.natDegree+1) ≤ s.fieldSpace

/-- The B1 subprogram starts from exactly the theorem's public input and returns
to its caller with both the canonical fixed-space basis and the original input. -/
theorem b1_phase_run {F : Type*} [Field F] [Fintype F] (P : Program) (entry resume : ℕ)
    (pre : Placed P 0 archiveInput) (jump : P[18]?=some (det (.jump entry)))
    (code : Placed P entry (bankCode entry resume B1Machine.b1Code)) (f : F[X]) (hm : f.Monic) (hs : Squarefree f)
    (hd : 0<f.natDegree) :
    ∃ (n : ℕ) (s : State F) (r : ℕ) (g : Fin r → F[X]),
      DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) s n ∧
      ValidBasis f g ∧ SavedBasis f g s resume := by
  classical
  let input := polynomialInput [Fintype.card F] [f]
  let w := f.natDegree+1
  obtain ⟨n,t,kn,kf,prep,init,savedQ,savedW,base,keep,matrix⟩ := archive_input_run P f pre resume
  have jumpPath := B2Machine.jump_run P t jump (show t.pc=18 from init.pc) init.live
  let u := {t with pc:=entry}
  have init' : Banked entry resume (2*(privateBase w+w)) kn kf (FieldRAM.initial input) u :=
    ⟨by simp [u,FieldRAM.initial,phasePc],init.live,init.nat,init.field,init.keptNat,init.keptField,init.cost,init.space⟩
  obtain ⟨out,⟨r,g,b,basis,header,tape⟩,time,ops,room,
      ⟨done,result,spent,peak⟩,cost,space⟩ := B1Machine.b1_complete F f hm hs hd
  let v := FieldRAM.run B1Machine.b1Code input time
  change v.status=.done at done
  change FieldRAM.readOutput v=out at result
  obtain ⟨k,z,run,finished⟩ := bank_run B1Machine.b1Code P input u code init' time (by change v.status≠.fault;rw [done];decide)
  change Banked entry resume _ kn kf v z at finished
  have nheader : (FieldRAM.readOutput v).naturals=r::(List.ofFn fun i => (g i).natDegree+1) := by rw [result];exact header
  have ftape : (FieldRAM.readOutput v).fields=basisFields g := by rw [result];exact tape
  have hlen : v.naturals 0=r+1 := by simpa [FieldRAM.readOutput] using congrArg List.length nheader
  have slen : v.naturals 1=(basisFields g).length := by simpa [FieldRAM.readOutput] using congrArg List.length ftape
  have rpos : 0 < v.naturals 0 := by omega
  have rank := congrArg (fun xs : List ℕ => xs[0]?) nheader
  change (List.ofFn fun i : Fin (v.naturals 0) => v.naturals (i.val+2))[0]?=_ at rank
  rw [List.getElem?_ofFn, dif_pos rpos] at rank
  have rreg : v.naturals 2=r := Option.some.inj rank
  refine ⟨_,z,r,g,prep.trans (jumpPath.trans run),⟨b,basis⟩,⟨by simpa [done] using finished.pc,finished.live,
    (finished.keptNat 3 (by decide)).trans savedQ,(finished.keptNat 4 (by decide)).trans savedW,
    (finished.keptNat 7 (by decide)).trans base,(finished.nat 2).trans rreg,(finished.nat 1).trans slen,
    ?_,fun i hi => (finished.keptField _).trans (keep i hi),?_,?_,?_,
    matrix.trans (det_path_space_mono (jumpPath.trans run))⟩⟩
  · intro i hi
    have idx : i+1<v.naturals 0 := by omega
    have wds := congrArg (fun xs : List ℕ => xs[i+1]?) nheader
    simp only [FieldRAM.readOutput,List.getElem?_ofFn,List.getElem?_cons_succ,dif_pos idx,dif_pos hi,
      Option.some.injEq] at wds
    exact (finished.nat _).trans (wds.trans (rowWidth_of_lt g i hi).symm)
  · intro i hi
    have idx : i<v.naturals 1 := by omega
    have elt := congrArg (fun xs : List F => xs[i]?) ftape
    simp only [FieldRAM.readOutput,List.getElem?_ofFn,dif_pos idx,List.getElem?_eq_getElem hi,
      Option.some.injEq] at elt
    exact (finished.field i).trans elt
  · exact finished.cost.trans_le (spent.trans_le cost)
  · have roomIn : input.fields.length=w := by simp [input,polynomialInput,polynomialCoefficients,w]
    change room ≤ input.fields.length + _ at space
    change v.fieldSpace=room at peak
    rw [roomIn] at space
    apply finished.space.trans
    apply max_le
    · dsimp [privateBase,w]
      nlinarith only [Nat.zero_le f.natDegree,Nat.zero_le (f.natDegree^2)]
    · dsimp [w] at *
      nlinarith only [peak,space,Nat.zero_le f.natDegree,Nat.zero_le (f.natDegree^2)]

end ANTLocal.Ch20.Berlekamp.Handoff
end
