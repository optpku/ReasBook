/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ScatterOutput
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation EDFMachine

structure PackedHeaders {F : Type*} [Field F] (s : State F) (ps : List F[X]) (span : ℕ) : Prop where
  count : s.naturals 0=2*ps.length
  fields : s.naturals 1=span
  width : ∀ i (hi : i < ps.length), s.naturals (2*i+2)=ps[i].natDegree+1
  mult : ∀ i (hi : i < ps.length), s.naturals (2*i+3)=1

set_option maxHeartbeats 1800000 in
theorem finish_headers {F : Type*} [Field F] (P : Program) (tail span : ℕ)
    (ps : List F[X]) (s : State F)
    (h : ScatterOutputAt s tail ps.length span ps) (pos : 0 < ps.length)
    (code : Placed P tail (controlCode scatterTail ++ [det .halt])) :
    ∃ out, DetPath P s out 8 ∧ PackedHeaders out ps span ∧ out.status=.done ∧
      out.fields=s.fields ∧ out.fieldOps=s.fieldOps ∧ out.fieldSpace=max s.fieldSpace span := by
  obtain ⟨ctl,endAt⟩ := placed_append code
  let m := controlState scatterTail s
  have path : DetPath P s m 7 := control_run P tail _ _ ctl h.pcEq h.live
  have posM : m.pc=tail+7 := by
    rw [(controlledState_frame scatterTail s).1,h.pcEq]
    rfl
  have loc : Placed P (tail+7) [det .halt] := endAt
  have fetch : P[m.pc]?=some (det .halt) := by rw [posM];simpa using loc 0 (by simp)
  let B := archiveBase ps.length
  let c := ps.length
  let w₀ := firstWidthValue ps
  have high : 10000 ≤ B := by dsimp [B,archiveBase];omega
  have frame : m.naturals =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update s.naturals 0 (2*c+1))
                  0 (2*c))
                1 (B+c+1))
              2 w₀)
            3 1)
          1 (B+c+2))
        1 span := by
    have first : s.naturals (B+c+1)=w₀ := h.archive.first
    have area : s.naturals (B+c+2)=span := h.archive.area
    have first' : s.naturals (B+(c+1))=w₀ := by simpa only [Nat.add_assoc] using first
    have area' : s.naturals (B+(c+2))=span := by simpa only [Nat.add_assoc] using area
    have once : 2*c+2-1=2*c+1 := by omega
    have twice : 2*c+1-1=2*c := by omega
    have old0 : s.naturals 0=2*c+2 := h.dest
    have old1 : s.naturals 1=B+c := h.source
    simp (disch:=omega) [m,controlState,scatterTail,NatCommand.apply,NatCommand.effect,
      old0,old1,h.one,Nat.add_assoc,first,area,first',area',once,twice]
  have liveM : m.status=.running := h.live
  have count : m.naturals 0=2*c := by simp [frame]
  have fields : m.naturals 1=span := by simp [frame]
  let out := {m with status:=.done, fieldSpace:=max m.fieldSpace span}
  have stop : DetPath P m out 1 := DetPath.one fetch (by
    simp [FieldRAM.step,liveM,det_fetch fetch,fields,out])
  refine ⟨out,path.trans stop,⟨count,fields,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro i hi
    by_cases hz : i=0
    · subst i
      have w : w₀=ps[0].natDegree+1 := by simp [w₀,firstWidthValue,List.getElem?_eq_getElem pos]
      change m.naturals 2=_
      rw [frame]
      simpa using w
    · change m.naturals (2*i+2)=_
      obtain ⟨n,_⟩ := h.written i (by omega) hi hi
      simpa (disch:=omega) [frame] using n
  · intro i hi
    by_cases hz : i=0
    · subst i
      change m.naturals 3=1
      simp [frame]
    · change m.naturals (2*i+3)=_
      obtain ⟨_,n⟩ := h.written i (by omega) hi hi
      simpa (disch:=omega) [frame] using n


private theorem header_list_length {F : Type*} [Field F] (ps : List F[X]) :
    ((ps.map fun p => [p.natDegree+1,1]).flatten).length=2*ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,List.length_nil,ih]
    omega

private theorem header_list_cell {F : Type*} [Field F] (ps : List F[X]) (i : ℕ)
    (hi : i < ps.length) (j : ℕ) (hj : j < 2) :
    ((ps.map fun p => [p.natDegree+1,1]).flatten)[2*i+j]'(by rw [header_list_length];omega) =
      ([ps[i].natDegree+1,1] : List ℕ)[j] := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,List.map_cons,List.flatten_cons,List.getElem_cons_zero]
      exact List.getElem_append_left (by simpa using hj)
    | succ i =>
      have bound : 2 ≤ 2*(i+1)+j := by omega
      have remains : i < ps.length := by simpa using hi
      simp only [List.map_cons,List.flatten_cons,List.getElem_cons_succ]
      rw [List.getElem_append_right (by simpa using bound)]
      exact (getElem_congr_idx (by simp;omega)).trans (ih i remains)

theorem exact_packed_output {F : Type*} [Field F] (out : State F) (ps : List F[X])
    (hdr : PackedHeaders out ps ((ps.map polynomialCoefficients).flatten).length)
    (cells : ∀ j (hj : j < ((ps.map polynomialCoefficients).flatten).length),
      out.fields j=((ps.map polynomialCoefficients).flatten)[j]) :
    FieldRAM.readOutput out=packedOutput ps := by
  unfold FieldRAM.readOutput packedOutput
  congr 1
  · apply List.ext_getElem
    · rw [List.length_ofFn,hdr.count,header_list_length]
    · intro x hx hy
      simp only [List.length_ofFn,hdr.count] at hx
      let i := x/2
      let j := x%2
      have iok : i < ps.length := by dsimp [i];omega
      have jok := Nat.mod_lt x (by decide : 0 < 2)
      have same : 2*i+j=x := by dsimp [i,j];omega
      have value : ((ps.map fun p => [p.natDegree+1,1]).flatten)[x]'hy =
          ([ps[i].natDegree+1,1] : List ℕ)[j] := by
        simpa only [same] using header_list_cell ps i iok j jok
      rw [List.getElem_ofFn,value]
      change out.naturals (x+2)=([ps[i].natDegree+1,1] : List ℕ)[j]
      apply (congrArg (fun n => out.naturals (n+2)) same.symm).trans
      by_cases e : j=0
      · simpa [e] using hdr.width i iok
      · have hj : j=1 := by change j < 2 at jok;omega
        simpa [hj,Nat.add_assoc] using hdr.mult i iok
  · apply List.ext_getElem
    · rw [List.length_ofFn,hdr.fields]
    · intro j hj hj'
      simp only [List.getElem_ofFn]
      exact cells j hj'

end ANTLocal.Ch20.Berlekamp.B2Machine
end
