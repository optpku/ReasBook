/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdRadical
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdPhase
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.SfdTransfer
open ANTLocal.Computation Polynomial RadicalProduct
noncomputable def blockData {F : Type*} [Field F] (bs : List (F[X]×ℕ)) := (bs.map fun b => polynomialCoefficients b.1).flatten
noncomputable def blockHeaders {F : Type*} [Field F] (bs : List (F[X]×ℕ)) := (bs.map fun b => [b.1.natDegree+1,b.2]).flatten

theorem header_width {F : Type*} [Field F] (bs : List (F[X]×ℕ)) (i : Fin bs.length) :
    ((blockHeaders bs)[2*i.val]?).getD 0 = (bs.get i).1.natDegree+1 := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change ((b.1.natDegree+1)::b.2::blockHeaders t)[2*(j.val+1)]?.getD 0=(t.get j).1.natDegree+1
      rw [show 2*(j.val+1)=j.val*2+1+1 by omega]
      simpa only [List.getElem?_cons_succ,Nat.mul_comm] using ih j

theorem header_exponent {F : Type*} [Field F] (bs : List (F[X]×ℕ)) (i : Fin bs.length) :
    ((blockHeaders bs)[2*i.val+1]?).getD 0 = (bs.get i).2 := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change ((b.1.natDegree+1)::b.2::blockHeaders t)[2*(j.val+1)+1]?.getD 0=_
      rw [show 2*(j.val+1)+1=(2*j.val+1)+1+1 by omega]
      exact ih j

private theorem dimensions {F : Type*} [Field F] (ps : List F[X])
    (valid : ∀p∈ps,p.Monic ∧ 0<p.natDegree) :
    ps.prod.Monic ∧ ps.prod.natDegree=degSum ps ∧ ps.length≤degSum ps ∧ widthSum ps≤2*degSum ps := by
  induction ps with
  | nil => simp [degSum,widthSum]
  | cons a t ih =>
    obtain ⟨monic,deg,len,width⟩ := ih fun p hp => valid p (List.mem_cons_of_mem _ hp)
    obtain ⟨m,d⟩ := valid a (by simp)
    refine ⟨m.mul monic,?_,?_,?_⟩
    · rw [List.prod_cons,natDegree_mul m.ne_zero monic.ne_zero,deg];rfl
    · change t.length+1≤a.natDegree+degSum t;omega
    · change a.natDegree+1+widthSum t≤2*(a.natDegree+degSum t);omega

theorem block_dimensions {F : Type*} [Field F] {f : F[X]} (bs : List (F[X]×ℕ))
    (sfd : squarefreeDecomposition f bs) (p : 0<f.natDegree) :
    let ps := bs.map Prod.fst
    bs.length≤f.natDegree ∧ (blockData bs).length=widthSum ps ∧ widthSum ps≤2*f.natDegree ∧
      degSum ps=(Handoff.squarefreeProduct bs).natDegree ∧ degSum ps≤f.natDegree := by
  let ps := bs.map Prod.fst
  obtain ⟨_,_,_,bound,_⟩ := Handoff.radical_spec bs sfd p
  have valid (a : F[X]) (ha : a∈ps) : a.Monic ∧ 0<a.natDegree := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨m,d,_,_⟩ := sfd.1 b hb
    exact ⟨m,Nat.pos_iff_ne_zero.mpr (fun n => d (eq_one_of_monic_natDegree_zero m n))⟩
  obtain ⟨_,deg,len,width⟩ := dimensions ps valid
  change ps.prod.natDegree≤f.natDegree at bound
  have s := deg ▸ bound
  refine ⟨?_,?_,(show widthSum ps≤2*f.natDegree by omega),deg.symm,s⟩
  · simpa only [ps,List.length_map] using len.trans s
  · simp [blockData,widthSum,List.map_map,Function.comp_def,polynomialCoefficients]

theorem packed_at {F : Type*} [Field F] (bs : List F[X]) (m : ℕ → F) (base : ℕ)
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

end ANTLocal.Ch20.Berlekamp.SfdTransfer
end
