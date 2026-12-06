/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPProductBuffers
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

theorem reverse_left (P : Program) (s : State F) {ell M b : ℕ} (g : F[X]) (dm : dimensions ell M)
    (bd : g.natDegree+b≤min M ell) (r : productRegs s ell M g.natDegree b)
    (loc : Placed P 1580 (arrStage reverseLeft 1580 1600)) (pc : s.pc=1580) (live : s.status=.running)
    (gCells : polySaved s ell M g) (room : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=1600 ∧ y.status=.running ∧ productRegs y ell M g.natDegree b ∧
      (∀ j≤g.natDegree,y.fields (11*span ell M+j)=g.coeff (g.natDegree-j)) ∧
      (∀ k, k<11*span ell M ∨ 12*span ell M≤k → y.fields k=s.fields k) ∧
      y.fieldOps=s.fieldOps ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  let d:=g.natDegree
  have sd : 2*min M ell+4<S:=dm.rows_lt
  have src : s.naturals 165+s.naturals 207=polyAddr ell M+2*d:=by rw [r.accumulator,r.dbl]
  have dst : s.naturals 175+s.naturals 193=11*S:=by rw [r.zero,Nat.add_zero]; exact r.buffer 3 (by decide)
  have dg : d≤min M ell:=by dsimp [d]; omega
  have startlt:=poly_window dm dg (le_refl g.natDegree)
  change polyAddr ell M+2*d<6*S at startlt
  obtain ⟨n,y,path,done,go,nat,vals,frm,cost,cap⟩:=
    arr_stage P reverseLeft 1580 1600 s loc pc live r.zero src dst r.lw room
      (fun i hi ↦ by change polyAddr ell M+2*d-2*i<24*S ∧ 11*S+1*i<24*S; change i<d+1 at hi; omega)
      (fun _ i hi j hj ↦ by change polyAddr ell M+2*d-2*i≠11*S+1*j; omega) (by decide)
  refine ⟨n,y,path,done,go,r.frame nat,?_,?_,cost,cap⟩
  · intro j hj
    have val:=vals j (Nat.lt_succ_of_le hj)
    change y.fields (11*S+1*j)=s.fields (polyAddr ell M+2*d-2*j) at val
    rw [one_mul,show polyAddr ell M+2*d-2*j=polyAddr ell M+2*(d-j) by change j≤d at hj; omega] at val
    exact val.trans (gCells _ (Nat.sub_le ..))
  · intro k hk
    apply frm
    intro i hi
    change k≠11*S+1*i
    change i<d+1 at hi
    change k<11*S ∨ 12*S≤k at hk
    omega

/-- The scalar factor is read from the actual even-address output of scalar
reconstruction, and multiplied by the incoming monic polynomial. The old
matrix stays available for the final finite coordinate test. -/
theorem multiply_stage (P : Program) (s : State F) (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (g u : F[X]) (dm : dimensions ell M) (bd : g.natDegree+u.natDegree≤min M ell)
    (loc : Placed P 1600 (rowStage productPort 1600 1640)) (pc : s.pc=1600) (live : s.status=.running)
    (r : productRegs s ell M g.natDegree u.natDegree)
    (left : ∀ j≤g.natDegree,s.fields (11*span ell M+j)=g.coeff (g.natDegree-j))
    (right : ∀ k≤2*g.natDegree+u.natDegree,s.fields (13*span ell M+k)=
      (if g.natDegree ≤ k then u.coeff (k-g.natDegree) else 0))
    (mat : matrixSaved s ell M seq) (size : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=1640 ∧ y.status=.running ∧ productRegs y ell M g.natDegree u.natDegree ∧
      (∀ i≤g.natDegree+u.natDegree,y.fields (14*span ell M+i)=(g*u).coeff i) ∧ matrixSaved y ell M seq ∧
      y.fieldOps=s.fieldOps+2*(g.natDegree+1)*(g.natDegree+u.natDegree+1) ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  let d:=g.natDegree
  let b:=u.natDegree
  have sl : 2*min M ell+4<S:=dm.rows_lt
  change d+b≤min M ell at bd
  have aff (j : ℕ) (hj : j<d+1) : 11*S+j*1<24*S ∧ (11*S+j*1<14*S ∨ 14*S+(d+b+1)≤11*S+j*1) ∧ 11*S+j*1≠16*S := by omega
  have bff (i : ℕ) (hi : i<d+b+1) (j : ℕ) (hj : j<d+1) :
      13*S+i*1+j*1<24*S ∧ (13*S+i*1+j*1<14*S ∨ 14*S+(d+b+1)≤13*S+i*1+j*1) ∧ 13*S+i*1+j*1≠16*S := by omega
  obtain ⟨n,y,p,atY,go,nt,vals,fm,charge,room⟩:=
    row_stage P productPort 1600 1640 s loc pc live r.zero (capacity ell M)
      r.lw r.ow (r.buffer 3 (by decide)) (r.buffer 5 (by decide)) r.one r.one r.one
      (r.buffer 6 (by decide)) (r.buffer 8 (by decide)) size (by change 14*S+(d+b+1)≤24*S; omega)
      (by change 16*S<24*S; omega) (by change 16*S<14*S ∨ 14*S+(d+b+1)≤16*S; omega) aff bff
  refine ⟨n,y,p,atY,go,r.frame nt,?_,?_,charge,room⟩
  · intro i hi
    rw [vals _ (Nat.lt_succ_of_le hi),←MPScalar.product_window]
    apply Finset.sum_congr rfl
    intro j hj
    have st : j≤d:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    change i≤d+b at hi
    have band : i+j≤2*g.natDegree+u.natDegree:=by change i+j≤2*d+b; omega
    simp only [Nat.mul_one,Nat.add_assoc,left _ st,right _ band]
  · intro i hi j
    have hm:=matrix_window hi j.isLt
    change matrixAddr ell M+2*(i*ell+j.val)<4*S at hm
    exact (fm _ (Or.inl (by omega)) (by omega)).trans (mat i hi j)
end ANTLocal.Ch18.MPReal
