/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeriesPackRow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Ch20.Berlekamp
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.B2Machine

/-- Serialize a whole padded matrix to contiguous coefficient data and a staged length
directory. Zero rows, empty matrices, and arbitrary trailing zeros are included. -/
theorem pack_rows_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src dst d stride stage : ℕ) (ps : List F[X]) (s : State F)
    (loc : Placed P e (packRowsCode e)) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : PackAt s e src dst d stride stage ps.length)
    (low : ∀ f∈ps, f.natDegree < d) (width : d ≤ stride)
    (data : ∀ i (hi : i < ps.length), ∀ j < d, s.fields (src+i*stride+j)=ps[i].coeff j)
    (apart : dst+d ≤ src) (cap : src+ps.length*stride ≤ s.fieldSpace) (high : 20 ≤ stage) :
    let coefficients := (ps.map polynomialCoefficients).flatten
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             PackAt z (e+21) (src+ps.length*stride) (dst+coefficients.length) d stride (stage+ps.length) 0 ∧
             (∀ i (hi : i < ps.length), z.naturals (stage+i) = ps[i].natDegree+1) ∧
             (∀ i, 20 ≤ i → (i < stage ∨ stage+ps.length ≤ i) → z.naturals i=s.naturals i) ∧
             (∀ j (hj : j < coefficients.length), z.fields (dst+j)=coefficients[j]) ∧
             (∀ j, j < dst ∨ dst+coefficients.length ≤ j → z.fields j=s.fields j) ∧
             z.fieldOps ≤ s.fieldOps+ps.length*d ∧ z.fieldSpace=s.fieldSpace := by
  let raw := RandomFieldRAM.deterministicCode P
  induction ps generalizing t src dst stage s with
  | nil =>
    obtain ⟨head,_⟩:=placed_append loc
    have branch := eq_branch_run P s
      (show P[e]?=some (det (.branchNatEq 11 6 (e+21) (e+1))) from head 0 (by simp)) st.pc st.live
    rw [if_pos (st.remaining.trans st.zero.symm)] at branch
    have halt_ := RadicalProduct.advance_path I branch (t:=t) entry
    refine ⟨1,?_⟩; dsimp only; rw [halt_]
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,List.map_nil,List.flatten_nil]
    refine ⟨?_,by simp,fun _ _ _ => trivial,by simp,fun _ _ => trivial,le_rfl,trivial⟩
    exact ⟨rfl,st.live,st.outPtr,st.source,st.width,st.zero,st.one,st.strideReg,st.remaining,st.staged⟩
  | cons f ps ih =>
    have sm := low f (by simp)
    have len : (polynomialCoefficients f).length = f.natDegree+1 := by simp [polynomialCoefficients]
    let tail := (ps.map polynomialCoefficients).flatten
    have hl : (f::ps).length=ps.length+1 := rfl
    rw [hl,Nat.succ_mul] at cap
    obtain ⟨k, next, putN, nframe, putF, fframe, ops, space⟩ :=
      pack_row_run P I t e src dst d stride stage ps.length f s loc entry st sm
        (fun j hj => by
          have got := data 0 (by simp) j hj
          change s.fields (src+0*stride+j)=f.coeff j at got
          simpa only [Nat.zero_mul,Nat.add_zero] using got)
        apart (by omega) high
    let u := FieldRAM.run raw I (t+k)
    have tailData (i) (hi : i < ps.length) (j) (hj : j < d) :
        u.fields (src+stride+i*stride+j)=ps[i].coeff j := by
      obtain eq := data (i+1) (by simpa using hi) j hj
      rw [List.getElem_cons_succ,Nat.succ_mul] at eq
      rw [fframe _ (.inr (by omega))]
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq
    obtain ⟨a, final_, stored, intactN, fields, intactF, cost, sized⟩ :=
      ih (t+k) (src+stride) (dst+(f.natDegree+1)) (stage+1) u rfl next
        (fun g hg => low g (by simp [hg])) tailData (by omega)
        (by change src+stride+ps.length*stride ≤ u.fieldSpace; change u.fieldSpace=s.fieldSpace at space; omega)
        (by omega)
    refine ⟨k+a,?_⟩; dsimp only
    rw [← Nat.add_assoc]
    simp only [List.map_cons,List.flatten_cons,List.length_append,len,List.length_cons,Nat.succ_mul]
    refine ⟨?_,?_,?_,?_,?_,?_,sized.trans space⟩
    · convert final_ using 1 <;> omega
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero,List.getElem_cons_zero]
        exact (intactN stage high (.inl (by omega))).trans putN
      | succ i =>
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.getElem_cons_succ]
          using stored i (by omega)
    · intro i hi span
      exact (intactN i hi (by omega)).trans (nframe i hi (by omega))
    · intro j hj
      by_cases front : j < f.natDegree+1
      · have short : j < (polynomialCoefficients f).length := by omega
        rw [List.getElem_append_left short]
        simp only [polynomialCoefficients,List.getElem_ofFn]
        exact (intactF (dst+j) (.inl (by omega))).trans (putF j front)
      · have l := fields (j-(f.natDegree+1)) (by dsimp only [tail] at *; omega)
        rw [List.getElem_append_right (by omega)]
        simp only [len]
        convert l using 2 <;> omega
    · intro j span
      exact (intactF j (by omega)).trans (fframe j (by omega))
    · change u.fieldOps ≤ s.fieldOps+d at ops
      omega

end ANTLocal.Ch20.FastFactor
end
