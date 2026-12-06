/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeriesPackStart
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.Machine

def batchOutputCode (e : ℕ) : Program :=
  frobeniusBatchCode e ++ (packStartCode ++ packRowsCode (e+470))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
/-- The exact two exponent lists of the exercise are serialized contiguously; the width
directory, code continuation and coefficients are now ready for the output-header flush. -/
theorem batch_output_run {F : Type*} [Field F] [Fintype F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h k : ℕ) (f xq : F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (qs : xq.natDegree < f.natDegree)
    (image : AdjoinRoot.mk f xq = AdjoinRoot.root f ^ Fintype.card F)
    (loc : Placed P e (batchOutputCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : BabyAt s e src h f xq 1) (args : ComposeArgs s src p temp h h)
    (input : ∀ i < h*h, s.fields (p+i) = ((X : F[X])%ₘf).coeff i)
    (untouched : ∀ j, p+h*h ≤ j → s.fields j=0)
    (hs : 9*f.natDegree+3 ≤ src) (sep : p=src+h*f.natDegree)
    (end1 : temp=p+((k+2)+1)*(h*h)) :
    let N := 2*(k+1)
    let upper := p+(N+1)*(h*h)
    let ps := composeTables f xq (k+2)
    let coeff := (ps.map polynomialCoefficients).flatten
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             z.pc=e+491 ∧ z.status=.running ∧ z.naturals 22=ps.length ∧ z.naturals 23=ps.length+64 ∧
             z.naturals 1=coeff.length ∧
             (∀ i (hi : i<ps.length), z.naturals (ps.length+64+2+i)=ps[i].natDegree+1) ∧
             (∀ j (hj : j<coeff.length), z.fields j=coeff[j]) ∧
             z.fieldOps ≤ s.fieldOps+2*(4*f.natDegree*f.natDegree*h)+
               (2*k+2)*(h*(4*f.natDegree*f.natDegree+2*f.natDegree*h))+N*f.natDegree ∧
             z.fieldSpace ≤ max s.fieldSpace (upper+1) := by
  let w := h*h
  let N := 2*(k+1)
  let ps := composeTables f xq (k+2)
  let lastBaby := p+(k+2)*w
  let upper := p+(N+1)*w
  let coeff := (ps.map polynomialCoefficients).flatten
  let raw := RandomFieldRAM.deterministicCode P
  have rowsLen : ps.length=N := by simp [ps,composeTables,N]; omega
  have upperEq : lastBaby+(k+1)*w=upper := by dsimp only [lastBaby,upper,N]; ring
  have lastEq : lastBaby+k*w=p+N*w := by dsimp only [lastBaby,N]; ring
  obtain ⟨whole,rest⟩ := placed_append loc
  obtain ⟨ports,pack⟩ := placed_append rest
  have l0 : (frobeniusBatchCode e).length=454 := rfl
  have l1 : packStartCode.length=16 := rfl
  have sl : Placed P (e+454) packStartCode := by simpa only [l0] using ports
  have pl : Placed P (e+470) (packRowsCode (e+470)) := by
    simpa only [l0,l1,Nat.add_assoc,Nat.reduceAdd] using pack
  obtain ⟨a, ready, firsts, seconds, spent, size⟩ :=
    frobenius_batch_run P I t e src p temp h k f xq hm hd fits qs image whole s entry
      st args input untouched hs sep end1
  let u := FieldRAM.run raw I (t+a)
  change HornerAt u (e+454) src (lastBaby+k*w) (lastBaby+(k+1)*w) h h f _ 0 at ready
  rw [lastEq,upperEq] at ready
  have pos : 0<w := hd.trans_le fits
  obtain ⟨v, route, init, count, directory, same, costV, spaceV⟩ :=
    pack_start_run P (e+454) src p upper h N f _ u sl ready sep pos
  have next := RadicalProduct.advance_path I route (t:=t+a) rfl
  have initialized : PackAt v (e+470) (p+w) 0 f.natDegree w (N+64+2) ps.length := by
    rw [rowsLen]; simpa only [Nat.add_assoc,Nat.reduceAdd] using init
  have low (y : F[X]) (hy : y∈ps) : y.natDegree<f.natDegree := by
    have dy := (composeTables_spec f xq hm (k+2) image).2.1 y hy
    by_cases zy : y=0
    · simpa [zy] using hd
    · rw [degree_eq_natDegree zy,degree_eq_natDegree hm.ne_zero] at dy
      exact_mod_cast dy
  have stored (i) (hi : i<ps.length) (j) (hj : j<f.natDegree) :
      v.fields (p+w+i*w+j)=ps[i].coeff j := by
    rw [same]
    let left := (List.range ((k+2)-1)).map (fun l => composeIterates f xq (l+1))
    let right := (List.range ((k+2)-1)).map (fun l => composeIterates f (composeIterates f xq (k+2)) (l+1))
    have lenLeft : left.length=k+1 := by simp [left]
    change u.fields (p+w+i*w+j) = (left++right)[i].coeff j
    by_cases ib : i<k+1
    · have lhs : p+w+i*w+j=p+(i+1)*w+j := by ring
      rw [lhs,firsts i ib j (hj.trans_le fits),List.getElem_append_left (show i<left.length by omega)]
      simp only [left,List.getElem_map,List.getElem_range]
    · have ix : i=k+1+(i-(k+1)) := by omega
      have lim : i-(k+1)<k+1 := by rw [rowsLen] at hi; dsimp only [N] at hi; omega
      have lhs : p+w+i*w+j = lastBaby+(i-(k+1))*w+j := by
        dsimp only [lastBaby]
        conv_lhs => rw [ix]
        ring
      rw [lhs,seconds _ lim j (hj.trans_le fits),List.getElem_append_right (show left.length ≤ i by omega)]
      simp only [right,List.getElem_map,List.getElem_range,lenLeft]
  have cap : p+w+ps.length*w ≤ v.fieldSpace := by
    rw [rowsLen,spaceV]
    apply le_max_of_le_right
    dsimp only [upper]; rw [Nat.succ_mul]; omega
  obtain ⟨b, done_, widths, outside, fields, _, costP, spaceP⟩ :=
    pack_rows_run P I (t+a+16) (e+470) (p+w) 0 f.natDegree w (N+64+2)
      ps v pl next initialized low fits stored (by omega) cap (by omega)
  refine ⟨a+16+b,?_⟩; dsimp only
  rw [show t+(a+16+b)=t+a+16+b by omega]
  refine ⟨done_.pc.trans (by omega),done_.live,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (outside 22 (by decide) (.inl (by omega))).trans (count.trans rowsLen.symm)
  · exact (outside 23 (by decide) (.inl (by omega))).trans (directory.trans (by rw [rowsLen]))
  · simpa only [Nat.zero_add] using done_.outPtr
  · intro i hi
    have eq := widths i hi
    rw [← rowsLen] at eq
    exact eq
  · intro j hj; simpa only [Nat.zero_add] using fields j hj
  · rw [costV,rowsLen] at costP
    change u.fieldOps=_ at spent; rw [spent] at costP; exact costP
  · rw [spaceP,spaceV]
    change u.fieldSpace≤max s.fieldSpace ((lastBaby+(k+1)*w)+1) at size
    rw [upperEq] at size
    exact max_le size (le_max_right ..)

end ANTLocal.Ch20.FastFactor
end
