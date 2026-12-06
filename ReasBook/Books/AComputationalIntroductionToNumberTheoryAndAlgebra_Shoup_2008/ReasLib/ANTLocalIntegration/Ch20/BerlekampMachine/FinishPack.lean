/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.FieldPacking
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ReadbackProof

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation EDFMachine

private theorem output_archive_init {F : Type*} [Field F] (s : State F) (pc W k q old : ℕ)
    (ps : List F[X]) (p : PackingAt s pc W k q old ps.length ps) (pos : 0 < ps.length) :
    let z := controlState packArchive s
    ScatterOutputAt z (pc+9) 1 ((ps.map polynomialCoefficients).flatten).length ps := by
  let B := archiveBase ps.length
  let c := ps.length
  let span := ((ps.map polynomialCoefficients).flatten).length
  let w₀ := firstWidthValue ps
  let z := controlState packArchive s
  have Bbig : 10000 ≤ B := by dsimp [B,archiveBase];omega
  have first : s.naturals B=w₀ := by
    have hw := p.written 0 pos pos
    simp [B,w₀,firstWidthValue,List.getElem?_eq_getElem pos] at hw ⊢
    exact hw
  have area : s.naturals packedDst=span := by
    simpa [fieldPrefix,span] using p.dst
  have frame : z.naturals =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update
                    (Function.update
                      (Function.update s.naturals firstWidth w₀) (B+c) 0)
                    archiveCursor (B+c+1))
                  (B+c+1) w₀)
                archiveCursor (B+c+2))
              (B+c+2) span)
            0 4)
          1 (B+1))
        2 1 := by
    have eq1 : s.naturals 216=B := p.archive
    have eq2 : s.naturals 217=B+c := p.archiveAt
    have eq3 : s.naturals 246=1 := p.controls.one
    have eq4 : s.naturals 245=0 := p.controls.zero
    have used : s.naturals 214=span := area
    simp (disch:=omega) [z,controlState,packArchive,NatCommand.apply,NatCommand.effect,
      firstWidth,archiveCursor,archiveReg,packedDst,ctlZero,ctlOne,eq1,eq2,eq3,eq4,first,used,Nat.add_assoc]
  change ScatterOutputAt z (pc+9) 1 span ps
  refine ⟨by rw [(controlledState_frame packArchive s).1,p.pcEq];rfl,p.live,
    by simp [frame],by simp [frame,B],by simp [frame],?_,by omega⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    have high : 10000 ≤ B+j := by omega
    change z.naturals (B+j)=_
    rw [frame]
    simpa (disch:=omega) [firstWidth,archiveCursor] using p.written j hj hj
  · change z.naturals (B+c)=0
    simp (disch:=omega) [frame,firstWidth,archiveCursor]
  · change z.naturals (B+c+1)=w₀
    simp (disch:=omega) [frame,firstWidth,archiveCursor]
  · change z.naturals (B+c+2)=span
    simp (disch:=omega) [frame,firstWidth,archiveCursor]

private theorem located_finish (P : Program) (entry : ℕ)
    (atCode : Placed P entry (finishCode entry)) :
    Placed P entry (controlCode packInit ++ packLoop (entry+8)) ∧
      Placed P (entry+25) (controlCode packArchive) ∧
      Placed P (entry+34) (scatterLoop (entry+34)) ∧
      Placed P (entry+42) (controlCode scatterTail ++ [det .halt]) := by
  change Placed P entry ((controlCode packInit ++ packLoop (entry+8)) ++
    (controlCode packArchive ++ (scatterLoop (entry+34) ++ (controlCode scatterTail ++ [det .halt])))) at atCode
  obtain ⟨pack,more⟩ := placed_append atCode
  obtain ⟨arch,more⟩ := placed_append more
  obtain ⟨scatter,tail⟩ := placed_append more
  exact ⟨pack,arch,scatter,tail⟩

set_option maxHeartbeats 1400000 in
/-- Finish the real tape by copying variable-width factors contiguously and
writing their natural headers without overwriting unread metadata. -/
theorem finish_run {F : Type*} [Field F] (P : Program) (entry k q old : ℕ)
    (f : F[X]) (ps : List F[X]) (s : State F)
    (loc : Placed P entry (finishCode entry)) (pc : s.pc=entry) (live : s.status=.running)
    (controls : AgendaControls s (f.natDegree+1) k q old ps.length)
    (pool : FactorPool s (f.natDegree+1) ps) (agenda : BlockAgenda f ps) (fpos : 0 < f.natDegree) :
    ∃ t z, DetPath P s z t ∧ 0 < t ∧ z.status=.done ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace ((128+ps.length)*(f.natDegree+1)) ∧
      FieldRAM.readOutput z=packedOutput ps := by
  have pos : 0 < ps.length := by
    by_contra! hp
    have nil := List.eq_nil_of_length_eq_zero (by omega : ps.length=0)
    have e : f=1 := by simpa [nil] using agenda.product.symm
    simp [e] at fpos
  let span := ((ps.map polynomialCoefficients).flatten).length
  obtain ⟨pack,prep,scatter,tail⟩ := located_finish P entry loc
  obtain ⟨t,m,did,record,cost,used⟩ := pack_run P entry (f.natDegree+1) k q old ps s pack
    pc live controls pool (packedBelowPool agenda)
  let a := controlState packArchive m
  have enter : DetPath P m a 9 := control_run P _ _ _ prep record.pcEq record.live
  have ready : ScatterOutputAt a (entry+34) 1 span ps := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using output_archive_init m _ _ _ _ _ ps record pos
  obtain ⟨u,last,stored,wrote,cells',cost',used'⟩ :=
    scatter_continue P (entry+34) 1 span (ps.length-1) ps a ready scatter (by omega) (by omega)
  obtain ⟨z,finish,hdr,done,cells'',cost'',used''⟩ :=
    finish_headers P (entry+42) span ps last wrote pos tail
  refine ⟨t+(9+(u+8)),z,did.trans (enter.trans (stored.trans finish)),by omega,done,
    cost''.trans (cost'.trans cost),?_,?_⟩
  · rw [used'',used',show a.fieldSpace=m.fieldSpace by rfl]
    apply max_le used
    exact (packedBelowPool agenda).trans (((Nat.mul_le_mul_right (f.natDegree+1))
      (by omega : 128 ≤ 128+ps.length)).trans (le_max_right _ _))
  · apply exact_packed_output z ps hdr
    intro j hj
    rw [cells'',cells',show a.fields=m.fields by rfl]
    have eq : fieldPrefix ps ps.length=(ps.map polynomialCoefficients).flatten := by simp [fieldPrefix]
    exact (record.copied j (eq.symm ▸ hj)).trans (getElem_congr_coll eq)

end ANTLocal.Ch20.Berlekamp.B2Machine
end
