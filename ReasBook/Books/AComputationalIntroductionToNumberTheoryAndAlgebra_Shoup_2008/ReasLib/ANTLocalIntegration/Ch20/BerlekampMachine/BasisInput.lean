/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisCommon

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open scoped BigOperators

noncomputable def b2Input {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X]) : FieldRAM.Input F :=
  polynomialInput [Fintype.card F,r] (f::List.ofFn g)

noncomputable def basisFields {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) : List F :=
  ((List.ofFn g).map polynomialCoefficients).flatten

theorem initial_width {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (i : ℕ) (hi : i < r) :
    (FieldRAM.initial (b2Input f g)).naturals (i+3)=rowWidth g i := by
  change ([Fintype.card F,r,f.natDegree+1]++(List.ofFn g).map (fun p => p.natDegree+1))[i+3]?.getD 0=_
  rw [show i+3=3+i by omega,List.getElem?_append_right (by simp),show
    ([Fintype.card F,r,f.natDegree+1] : List ℕ).length=3 from rfl,Nat.add_sub_cancel_left,
    List.getElem?_map]
  rfl

private theorem rowWidth_tail {F : Type*} [Field F] {r : ℕ} (g : Fin (r+1) → F[X]) (i : ℕ) :
    rowWidth g (i+1)=rowWidth (fun j => g j.succ) i := by
  simp [rowWidth,List.ofFn_succ]

private theorem rowOffset_tail {F : Type*} [Field F] {r : ℕ} (g : Fin (r+1) → F[X]) (w i : ℕ) :
    rowOffset g w (i+1)=(g 0).natDegree+1+rowOffset (fun j => g j.succ) w i := by
  have first : rowWidth g 0=(g 0).natDegree+1 := rowWidth_of_lt g 0 (Nat.zero_lt_succ r)
  simp only [rowOffset,Finset.sum_range_succ',rowWidth_tail,first]
  omega

theorem basisFields_length {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) :
    (basisFields g).length=rowOffset g 0 r := by
  induction r with
  | zero => simp [basisFields,rowOffset]
  | succ r ih =>
    have e : basisFields g=polynomialCoefficients (g 0) ++ basisFields (fun j => g j.succ) := by
      simp [basisFields,List.ofFn_succ]
    rw [e,List.length_append,rowOffset_tail,ih]
    simp [polynomialCoefficients]

theorem b2Input_span {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X]) :
    (b2Input f g).fields.length=rowOffset g (f.natDegree+1) r := by
  change (polynomialCoefficients f++basisFields g).length=_
  rw [List.length_append,basisFields_length]
  simp [polynomialCoefficients,rowOffset]

private theorem basisFields_coeff {F : Type*} [Field F] {r : ℕ} (g : Fin r → F[X]) (i : Fin r) (j : ℕ)
    (hj : j < rowWidth g i) :
    (basisFields g)[rowOffset g 0 i+j]?=some ((g i).coeff j) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    have e : basisFields g=polynomialCoefficients (g 0) ++ basisFields (fun j => g j.succ) := by
      simp [basisFields,List.ofFn_succ]
    refine Fin.cases ?_ (fun k => ?_) i hj
    · intro h
      change j < rowWidth g 0 at h
      have bound : j < (polynomialCoefficients (g 0)).length := by
        rw [rowWidth_of_lt g 0 (Nat.zero_lt_succ r)] at h
        simpa [polynomialCoefficients] using h
      have row0 : rowOffset g 0 0=0 := by simp [rowOffset]
      rw [e,Fin.val_zero,row0,Nat.zero_add,List.getElem?_append_left bound]
      simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos (by
        simpa [polynomialCoefficients] using bound : j < (g 0).natDegree+1)]
    · intro h
      change (basisFields g)[rowOffset g 0 (k.val+1)+j]?=some ((g k.succ).coeff j)
      have h' : j < rowWidth (fun j => g j.succ) k := by
        simpa only [Fin.val_succ,rowWidth_tail] using h
      have head : (polynomialCoefficients (g 0)).length=(g 0).natDegree+1 := by simp [polynomialCoefficients]
      rw [e,rowOffset_tail,Nat.add_assoc,List.getElem?_append_right (by simp [head]),head,Nat.add_sub_cancel_left]
      exact ih (fun k => g k.succ) k h'

theorem initial_basis_coeff {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (i : Fin r) (j : ℕ) (hj : j < rowWidth g i) :
    (FieldRAM.initial (b2Input f g)).fields (rowOffset g (f.natDegree+1) i+j)=(g i).coeff j := by
  change (polynomialCoefficients f++basisFields g)[rowOffset g (f.natDegree+1) i+j]?.getD 0=_
  have head : (polynomialCoefficients f).length=f.natDegree+1 := by simp [polynomialCoefficients]
  have offset : rowOffset g (f.natDegree+1) i+j=f.natDegree+1+(rowOffset g 0 i+j) := by
    simp [rowOffset,Nat.add_assoc]
  rw [offset,List.getElem?_append_right (by simp [head]),head,Nat.add_sub_cancel_left,
    basisFields_coeff g i j hj]
  rfl

theorem initial_input_coeff {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (i : ℕ) (hi : i < f.natDegree+1) :
    (FieldRAM.initial (b2Input f g)).fields i=f.coeff i := by
  change (polynomialCoefficients f++basisFields g)[i]?.getD 0=_
  rw [List.getElem?_append_left (by simpa [polynomialCoefficients] using hi)]
  simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos hi,Option.getD_some]

theorem validBasis_row_width {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {f : F[X]} {g : Fin r → F[X]} (monic : f.Monic) (pos : 0 < f.natDegree)
    (valid : ValidBasis f g) (i : ℕ) (hi : i < r) : rowWidth g i ≤ f.natDegree := by
  obtain ⟨_,e⟩ := valid
  rw [rowWidth_of_lt g i hi]
  by_cases zero : g ⟨i,hi⟩=0
  · simpa [zero] using Nat.succ_le_of_lt pos
  have h := (e ⟨i,hi⟩).1
  rw [degree_eq_natDegree monic.ne_zero,degree_eq_natDegree zero] at h
  exact Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp h)

theorem span_in_work_bound {F : Type*} [Field F] {r : ℕ} {f : F[X]} {g : Fin r → F[X]}
    (rle : r≤f.natDegree) (size : ∀ i<r, rowWidth g i≤f.natDegree+1) :
    rowOffset g (f.natDegree+1) r ≤ (f.natDegree+1)^2 := by
  apply (rowOffset_bound g (f.natDegree+1) r size).trans
  rw [pow_two,show (f.natDegree+1)*(f.natDegree+1)=(f.natDegree+1)+f.natDegree*(f.natDegree+1) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ rle) _

theorem sample_natDegree_lt {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {f : F[X]} {g : Fin r → F[X]} (monic : f.Monic) (pos : 0<f.natDegree)
    (valid : ValidBasis f g) (c : Fin r → F) :
    (samplePolynomial g c).natDegree < f.natDegree := by
  let v := samplePolynomial g c
  change v.natDegree < f.natDegree
  by_contra h
  have degree : f.natDegree≤v.natDegree := by omega
  have leading : v.leadingCoeff=0 := by
    change (samplePolynomial g c).coeff v.natDegree=0
    rw [samplePolynomial,Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have fit := validBasis_row_width monic pos valid i.val i.isLt
    rw [rowWidth_of_lt g i.val i.isLt] at fit
    change (g i).natDegree+1≤f.natDegree at fit
    have gone : (g i).coeff v.natDegree=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_C_mul,gone,mul_zero]
  have v0 := Polynomial.leadingCoeff_eq_zero.mp leading
  rw [v0,Polynomial.natDegree_zero] at degree
  omega

theorem counted_basis_charge_le {F : Type*} [Field F] {r : ℕ}
    (g : Fin r → F[X]) (w : ℕ) (size : ∀ i < r, rowWidth g i≤w) :
    2*(rowOffset g w r-w)+r ≤ (2*w+1)*r := by
  have h := rowOffset_bound g w r size
  have span : rowOffset g w r-w≤r*w := by omega
  calc
    _ ≤ 2*(r*w)+r := Nat.add_le_add_right (Nat.mul_le_mul_left _ span) _
    _ = _ := by ring

end ANTLocal.Ch20.Berlekamp.Machine
end
