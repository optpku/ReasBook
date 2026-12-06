/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RadicalSweep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.MultiplicityRestore
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.RadicalProduct
open ANTLocal.Computation Polynomial

noncomputable def productInput {F : Type*} [Field F] (bs : List F[X]) (w : ℕ) : FieldRAM.Input F :=
  polynomialInput (List.replicate 400 0 ++ [bs.length,w]) bs

private theorem packed_at {F : Type*} [Field F] (bs : List F[X]) (m : ℕ → F) (base : ℕ)
    (h : ∀ i (hi : i<(bs.map polynomialCoefficients).flatten.length),
      m (base+i)=(bs.map polynomialCoefficients).flatten[i]) : BlocksAt m base bs := by
  induction bs generalizing base with
  | nil => trivial
  | cons b bs ih =>
    have len : (polynomialCoefficients b).length=b.natDegree+1 := by simp [polynomialCoefficients]
    change ∀ i (hi : i<((polynomialCoefficients b)++(bs.map polynomialCoefficients).flatten).length),
      m (base+i)=((polynomialCoefficients b)++(bs.map polynomialCoefficients).flatten)[i] at h
    constructor
    · intro i hi
      have small : i<(polynomialCoefficients b).length := by omega
      have hit := h i (by simp;omega)
      rw [List.getElem_append_left small] at hit
      exact hit.trans (List.getElem_ofFn _)
    · apply ih
      intro i hi
      have hit := h ((polynomialCoefficients b).length+i) (by rw [List.length_append];omega)
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at hit
      simp only [Nat.add_sub_cancel_left] at hit
      simpa only [len,Nat.add_assoc] using hit

private theorem canonical {F : Type*} [Field F] (bs : List F[X]) (w : ℕ) :
    let I := productInput bs w
    (FieldRAM.initial I).naturals 401=w ∧ (FieldRAM.initial I).naturals 400=bs.length ∧
    (∀ i : Fin bs.length, (FieldRAM.initial I).naturals (402+i.val)=(bs.get i).natDegree+1) ∧
    BlocksAt (FieldRAM.initial I).fields 0 bs := by
  let I := productInput bs w
  have read (i) (hi : i<([bs.length,w]++bs.map (fun p : F[X] => p.natDegree+1)).length) :
      (FieldRAM.initial I).naturals (400+i)=([bs.length,w]++bs.map (fun p : F[X] => p.natDegree+1))[i] := by
    change (((List.replicate 400 0++[bs.length,w])++_)[400+i]?).getD 0=_
    rw [List.append_assoc,List.getElem?_append_right (show (List.replicate 400 (0:ℕ)).length≤400+i by rw [List.length_replicate];omega),List.length_replicate,
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi]
    rfl
  refine ⟨read 1 (by simp),read 0 (by simp),?_,?_⟩
  · intro i
    have got := read (i.val+1+1) (by simp)
    change (FieldRAM.initial I).naturals (402+i.val)=_
    rw [List.get_eq_getElem]
    simpa only [List.cons_append,List.nil_append,List.getElem_cons_succ,List.getElem_map,
      show 400+(i.val+1+1)=402+i.val by omega] using got
  · apply packed_at
    intro i hi
    change ((bs.map polynomialCoefficients).flatten[0+i]?).getD 0=_
    rw [Nat.zero_add,List.getElem?_eq_getElem hi];rfl

private theorem monic_list {F : Type*} [Field F] (bs : List F[X])
    (monic : ∀ p∈bs,p.Monic) : bs.prod.Monic := by
  induction bs with
  | nil => simp
  | cons a t ih => exact (monic a (by simp)).mul (ih (fun p hp => monic p (List.mem_cons_of_mem _ hp)))

private theorem sum_degrees {F : Type*} [Field F] (bs : List F[X])
    (monic : ∀p∈bs,p.Monic) : bs.prod.natDegree=degSum bs := by
  induction bs with
  | nil => simp [degSum]
  | cons a t ih =>
    have tail := fun p hp => monic p (List.mem_cons_of_mem _ hp)
    have prodM := monic_list t tail
    rw [List.prod_cons,Polynomial.natDegree_mul (monic a (by simp)).ne_zero prodM.ne_zero,ih tail]
    rfl

private theorem width_bound {F : Type*} [Field F] (bs : List F[X]) (pos : ∀p∈bs,0<p.natDegree) :
    widthSum bs≤2*degSum bs := by
  induction bs with
  | nil => simp [widthSum,degSum]
  | cons a t ih =>
    have hd := pos a (by simp)
    have ht := ih (fun p hp => pos p (List.mem_cons_of_mem _ hp))
    change a.natDegree+1+widthSum t≤2*(a.natDegree+degSum t);omega

/-- Compute the radical of the original polynomial in a real dense RAM, using the
coefficient lists returned by its SFD. The abstract product and the output cells coincide,
including the leading coefficient, with at most four times the squared input width in operations. -/
theorem sfd_radical {F : Type*} [Field F] {f : F[X]} (bs : List (F[X]×ℕ))
    (h : squarefreeDecomposition f bs) (pos : 0<f.natDegree) :
    let ps := bs.map Prod.fst
    let I := productInput ps (f.natDegree+1)
    ∃ fuel ops space out, FieldRAM.Executes productCode I out fuel ops space ∧
      out.naturals=[] ∧ out.fields=polynomialCoefficients (Handoff.squarefreeProduct bs) ∧
      ops≤4*(f.natDegree+1)^2 ∧ space≤max I.fields.length (6*(f.natDegree+1)+1) := by
  let ps := bs.map Prod.fst
  obtain ⟨_,_,_,bound,_⟩ := Handoff.radical_spec bs h pos
  have each (p : F[X]) (hp : p∈ps) : p.Monic ∧ 0<p.natDegree := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    obtain ⟨m,d,_,_⟩ := h.1 b hb
    exact ⟨m,Nat.pos_iff_ne_zero.mpr (fun n => d (Polynomial.eq_one_of_monic_natDegree_zero m n))⟩
  have degree := sum_degrees ps fun p hp => (each p hp).1
  have width := width_bound ps fun p hp => (each p hp).2
  change ps.prod.natDegree≤f.natDegree at bound
  have d : degSum ps≤f.natDegree := degree ▸ bound
  obtain ⟨w,r,table,memory⟩ := canonical ps (f.natDegree+1)
  obtain ⟨fuel,ops,space,out,ran,noNat,result,cost,room⟩ := product_run (productInput ps (f.natDegree+1))
    ps (f.natDegree+1) w r table memory (by omega) (by omega)
  refine ⟨fuel,ops,space,out,ran,noNat,?_,?_,room⟩
  · change out.fields=polynomialCoefficients ps.prod
    rw [result]
    apply List.ext_getElem
    · simp only [polynomialCoefficients,List.length_ofFn,degree]
    · intro i h j
      simp only [polynomialCoefficients,List.getElem_ofFn]
  · have boundWidth : widthSum ps≤2*(f.natDegree+1) := by omega
    calc
      _ ≤ _ := cost
      _ ≤ 2*(f.natDegree+1)*(2*(f.natDegree+1)) := Nat.mul_le_mul_left _ boundWidth
      _ = _ := by ring

end ANTLocal.Ch20.Berlekamp.RadicalProduct
end
