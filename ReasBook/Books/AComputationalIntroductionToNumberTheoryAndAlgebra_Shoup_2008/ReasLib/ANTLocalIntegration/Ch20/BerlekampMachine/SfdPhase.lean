/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.SfdLinear
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseB1
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine Polynomial

structure SavedSFD {F : Type*} [Field F] [Fintype F] (f : F[X])
    (blocks : List (F[X]×ℕ)) (s : State F) (resume C : ℕ) (matrix : Bool := true) : Prop where
  pc : s.pc=resume
  live : s.status=.running
  fieldCard : s.naturals 7=Fintype.card F
  width : s.naturals 9=f.natDegree+1
  count : s.naturals 0=2*blocks.length
  cells : s.naturals 2=((blocks.map fun b => polynomialCoefficients b.1).flatten).length
  header : ∀ i (hi : i<2*blocks.length), s.naturals (evenCell (i+2))=
    ((blocks.map (fun z => [z.1.natDegree+1,z.2])).flatten)[i]?.getD 0
  packed : ∀ i (hi : i<((blocks.map fun b => polynomialCoefficients b.1).flatten).length),
    s.fields (evenCell i)=((blocks.map fun b => polynomialCoefficients b.1).flatten)[i]
  source : ∀ i, i<f.natDegree+1 → s.fields (oddCell (archiveBaseFor matrix (f.natDegree+1)+i))=f.coeff i
  cost : s.fieldOps ≤ C*(f.natDegree^2+f.natDegree*Nat.size (Fintype.card F))
  space : s.fieldSpace ≤ (2*C+6)*(if matrix then (f.natDegree+1)^2 else f.natDegree+1)

private theorem pairs_length {F : Type*} [Field F] (blocks : List (F[X]×ℕ)) :
    ((blocks.map (fun z => [z.1.natDegree+1,z.2])).flatten).length=2*blocks.length := by
  induction blocks with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons,List.flatten_cons,List.cons_append,List.nil_append,
      List.length_cons];omega

/-- Link the complete cardinality-only SFD into a caller. Its physical output is
a protected dense block table with original exponents. The original input degree,
cardinality and field coefficients survive and the physical machine is still running. -/
theorem public_sfd_phase_for (matrix : Bool) :
    ∃ (body : FieldRAM.Program) (C : ℕ), 0<C ∧
    ∀ {F : Type*} [Field F] [Fintype F] (P : Program) (entry resume : ℕ)
      (pre : Placed P 0 (archiveInputFor matrix)) (jump : P[18]?=some (det (.jump entry)))
      (code : Placed P entry (bankCode entry resume body)) (f : F[X]),
      f.Monic → 0<f.natDegree →
      ∃ n s blocks, DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) s n ∧
        squarefreeDecomposition f blocks ∧ SavedSFD f blocks s resume C matrix := by
  let body := PublicSFD.tape (SquarefreeKernels.sfdTape SquarefreeKernels.sfdBody)
  let C : ℕ := 1024
  refine ⟨body,C,by decide,?_⟩
  intro F _ _ P entry resume pre jump code f monic hd
  let input := polynomialInput [Fintype.card F] [f]
  let w := f.natDegree+1
  obtain ⟨n,t,kn,kf,prep,init,q,width,home,keep,_⟩ := archive_input_run_for matrix P f pre resume
  let u := {t with pc:=entry}
  have jp := B2Machine.jump_run P t jump (show t.pc=18 from init.pc) init.live
  have first : Banked entry resume (2*(archiveBaseFor matrix w+w)) kn kf (FieldRAM.initial input) u :=
    ⟨by simp [u,phasePc,FieldRAM.initial],init.live,init.nat,init.field,init.keptNat,init.keptField,
      init.cost,init.space⟩
  obtain ⟨out,blocks,encoded,sfd,fuel,ops,space,⟨stop,value,used,allocated⟩,cost,room⟩ :=
    CompactFactor.sfd_public_linear f monic hd
  let v := FieldRAM.run body input fuel
  change v.status=.done at stop
  change FieldRAM.readOutput v=out at value
  obtain ⟨k,z,run,done⟩ := bank_run body P input u code first fuel
    (by change v.status≠.fault;rw [stop];decide)
  change Banked entry resume _ kn kf v z at done
  have natTape := (congrArg FieldRAM.Output.naturals value).trans encoded.1
  have fieldTape := (congrArg FieldRAM.Output.fields value).trans encoded.2
  have r := congrArg List.length natTape
  simp only [FieldRAM.readOutput,List.length_ofFn,pairs_length] at r
  have l := congrArg List.length fieldTape
  simp only [FieldRAM.readOutput,List.length_ofFn] at l
  refine ⟨_,z,blocks,prep.trans (jp.trans run),sfd,?_,done.live,
    (done.keptNat 3 (by decide)).trans q,(done.keptNat 4 (by decide)).trans width,
    (done.nat 0).trans r,(done.nat 1).trans l,?_,?_,?_,?_,?_⟩
  · simpa only [stop,if_pos] using done.pc
  · intro i hi
    have vNat := congrArg (fun ns : List ℕ => ns[i]?.getD 0) natTape
    have small : i<v.naturals 0 := by omega
    change (List.ofFn (fun j : Fin (v.naturals 0) => v.naturals (j.val+2)))[i]?.getD 0=_ at vNat
    rw [List.getElem?_eq_getElem (by simpa using small)] at vNat
    exact (done.nat (i+2)).trans (by simpa only [Option.getD_some,List.getElem_ofFn] using vNat)
  · intro i hi
    have field := congrArg (fun xs : List F => xs[i]?) fieldTape
    have small : i<v.naturals 1 := by omega
    change (List.ofFn (fun j : Fin (v.naturals 1) => v.fields j.val))[i]?=_ at field
    rw [List.getElem?_eq_getElem (by simpa using small),List.getElem_ofFn,List.getElem?_eq_getElem hi,
      Option.some.injEq] at field
    exact (done.field i).trans field
  · intro i hi
    exact (done.keptField _).trans (keep i hi)
  · exact done.cost.le.trans (used.le.trans cost)
  · have size : input.fields.length=w := by simp [input,polynomialInput,polynomialCoefficients,w]
    change space ≤ input.fields.length+(13*(f.natDegree+16)+10) at room
    change v.fieldSpace=space at allocated
    have a := done.space
    rw [allocated] at a
    rw [size] at room
    have W : 1≤w := Nat.le_add_left 1 f.natDegree
    have sub : w-1≤w := Nat.sub_le _ _
    have sq := Nat.mul_self_le_mul_self sub
    have ww : w≤w^2 := by nlinarith only [Nat.mul_le_mul_left w W]
    have deg : f.natDegree<w := Nat.lt_succ_self _
    cases matrix
    · change z.fieldSpace≤2054*w
      change z.fieldSpace≤max (2*(w+w)) (2*space) at a
      omega
    · change z.fieldSpace≤2054*w^2
      change z.fieldSpace≤max (2*((w-1)^2+w+w)) (2*space) at a
      simp only [←pow_two] at sq
      apply a.trans;apply max_le <;> nlinarith

theorem public_sfd_phase :
    ∃ (body : FieldRAM.Program) (C : ℕ), 0<C ∧
    ∀ {F : Type*} [Field F] [Fintype F] (P : Program) (entry resume : ℕ)
      (pre : Placed P 0 archiveInput) (jump : P[18]?=some (det (.jump entry)))
      (code : Placed P entry (bankCode entry resume body)) (f : F[X]),
      f.Monic → 0<f.natDegree →
      ∃ n s blocks, DetPath P (FieldRAM.initial (polynomialInput [Fintype.card F] [f])) s n ∧
        squarefreeDecomposition f blocks ∧ SavedSFD f blocks s resume C := public_sfd_phase_for true

end ANTLocal.Ch20.Berlekamp.Handoff
end
