/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BlockDot
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.B2Machine
open scoped BigOperators

/-- Accumulate an entire rectangular coefficient block. The field-address bound
uses just the occupied rectangle, the coefficient vector, and the work vector. -/
theorem dot_sweep {F : Type*} [Field F] (P : Program) (e src coef dst temp d n : ℕ)
    (M : ℕ → ℕ → F) (c : ℕ → F) (s : State F) (loc : Placed P e (dotCode e))
    (st : DotAt s e src coef dst temp d n)
    (rows : ∀ i<n, ∀ j<d, s.fields (src+i*d+j)=M i j)
    (weights : ∀ i<n,s.fields (coef+i)=c i)
    (md : src+n*d≤dst ∨ dst+d≤src) (cd : coef+n≤dst ∨ dst+d≤coef)
    (td : temp<dst ∨ dst+d≤temp) (tm : temp<src ∨ src+n*d≤temp)
    (tc : temp<coef ∨ coef+n≤temp) :
    ∃ ticks z, DetPath P s z ticks ∧ DotAt z (e+15) (src+n*d) (coef+n) dst temp d 0 ∧
      (∀ i,¬dotTouched i → z.naturals i=s.naturals i) ∧
      (∀ j<d,z.fields (dst+j)=s.fields (dst+j)+∑ i ∈ Finset.range n,c i*M i j) ∧
      (∀ j,(j<dst ∨ dst+d≤j) → j≠temp → z.fields j=s.fields j) ∧
      z.fieldOps=s.fieldOps+2*d*n ∧ z.fieldSpace≤max s.fieldSpace
        (max (src+n*d) (max (dst+d) (max (coef+n) (temp+1)))) := by
  induction n generalizing s src coef M c with
  | zero =>
    obtain ⟨guard,_⟩:=placed_append loc
    have stop := eq_branch_run P s (show P[e]?=some (det (.branchNatEq rowsLeft ctlZero (e+15) (e+1))) from by simpa using guard 0 (by simp)) st.pc st.go
    rw [if_pos (st.left.trans st.zero.symm)] at stop
    refine ⟨_,_,stop,?_,fun _ _=>rfl,?_,fun _ _ _=>rfl,by simp,le_max_left ..⟩
    · simpa using (DotAt.mk (e:=e+15) rfl st.go st.mat st.coeff st.out_ st.scratch st.width st.left st.zero st.one :
        DotAt {s with pc:=e+15} (e+15) src coef dst temp d 0)
    · intros;simp
  | succ n ih =>
    rw [Nat.succ_mul] at md tm ⊢
    obtain ⟨k,v,h,vs,nv,values,frame,cost,space⟩:=dot_one P e src coef dst temp d n s loc st
      (by omega) (by omega) td (by omega) (by omega)
    have nextRows (i) (hi:i<n) (j) (hj:j<d) : v.fields (src+d+i*d+j)=M (i+1) j := by
      have sub:=Nat.mul_le_mul_right d (show i+1≤n by omega)
      rw [Nat.succ_mul] at sub
      rw [frame _ (by omega) (by omega)]
      simpa only [Nat.succ_mul,Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using rows (i+1) (by omega) j hj
    have nextCoeffs (i) (hi:i<n) : v.fields (coef+1+i)=c (i+1) := by
      rw [frame _ (by omega) (by omega)]
      simpa only [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using weights (i+1) (by omega)
    obtain ⟨k',z,h',st',nz,vals,fr,fee,room⟩:=ih (src+d) (coef+1) (fun i => M (i+1)) (fun i=>c (i+1))
      v vs nextRows nextCoeffs (by omega) (by omega) (by omega) (by omega)
    refine ⟨_,z,h.trans h',?_,fun i hi=>(nz i hi).trans (nv i hi),?_,
      fun j a b=>(fr j a b).trans (frame j a b),?_,?_⟩
    · convert st' using 1 <;> omega
    · intro j hj
      have a:=rows 0 (by omega) j hj
      have b:=weights 0 (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at a b
      rw [vals j hj,values j hj,a,b,Finset.sum_range_succ']
      ring
    · rw [fee,cost,Nat.mul_succ];omega
    · exact room.trans (by omega)

end ANTLocal.Ch20.FastFactor
end
