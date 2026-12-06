/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPProductProgram
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

def saveCandidate : transfer := ⟨31,43,15,43,55,1,2,false,.copy⟩
def pairingPort : spec := ⟨55,1,31,13,45,41,47,33,35⟩
def scanHead : List NatCommand := [.add 72 183 193,.add 73 183 151,.constant 74 1]
def testCode : Program := controlCode scanHead ++ deterministic (MPScalar.stopCode 1693 1720 1760)

/-- Install the freshly multiplied candidate on the protected tape before
the source stop decision. The candidate bank at 14*S remains readable. -/
theorem save_candidate (P : Program) (s : State F) {ell M d b : ℕ} (seq : ℕ → Fin ell → F) (h : F[X])
    (dm : dimensions ell M) (bd : d+b≤min M ell) (hp : h.natDegree=d+b) (r : productRegs s ell M d b)
    (loc : Placed P 1640 (arrStage saveCandidate 1640 1660)) (pc : s.pc=1640) (live : s.status=.running)
    (mat : matrixSaved s ell M seq) (cand : ∀ i≤d+b,s.fields (14*span ell M+i)=h.coeff i)
    (room : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=1660 ∧ y.status=.running ∧ productRegs y ell M d b ∧
      matrixSaved y ell M seq ∧ polySaved y ell M h ∧ (∀ i≤d+b,y.fields (14*span ell M+i)=h.coeff i) ∧
      y.fieldOps=s.fieldOps ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  have sl : 2*min M ell+4<S:=dm.rows_lt
  have src : s.naturals 181+s.naturals 193=14*S := by rw [r.zero,Nat.add_zero]; exact r.buffer 6 (by decide)
  have dst : s.naturals 165+s.naturals 193=polyAddr ell M:=by rw [r.zero,Nat.add_zero,r.accumulator]
  obtain ⟨n,y,trace,pcY,go,nt,vals,frm,fee,cap⟩:=
    arr_stage P saveCandidate 1640 1660 s loc pc live r.zero src dst r.ow room
      (fun i hi ↦ by change 14*S+1*i<24*S ∧ 4*S+1+2*i<24*S; omega)
      (fun _ i hi j hj ↦ by change 14*S+1*i≠4*S+1+2*j; omega) (by decide)
  refine ⟨n,y,trace,pcY,go,r.frame nt,?_,?_,?_,fee,cap⟩
  · intro i hi j
    have mm:=matrix_window hi j.isLt
    change matrixAddr ell M+2*(i*ell+j.val)<4*S at mm
    exact (frm _ (fun k _ ↦ by change _≠4*S+1+2*k; omega)).trans (mat i hi j)
  · intro i hi
    rw [hp] at hi
    exact (by simpa [saveCandidate,MPArray.valueAt,address] using vals i (Nat.lt_succ_of_le hi) : y.fields (polyAddr ell M+2*i)=s.fields (14*S+i)) |>.trans (cand i hi)
  · intro i hi
    exact (frm _ (fun k hk ↦ by change 14*S+i≠4*S+1+2*k; omega)).trans (cand i hi)

theorem pair_candidate (P : Program) (s : State F) {ell M d b : ℕ} (seq : ℕ → Fin ell → F) (h : F[X])
    (dm : dimensions ell M) (bd : d+b≤min M ell) (hp : h.natDegree=d+b) (r : productRegs s ell M d b)
    (loc : Placed P 1660 (rowStage pairingPort 1660 1690)) (pc : s.pc=1660) (live : s.status=.running)
    (mat : matrixSaved s ell M seq) (gs : polySaved s ell M h)
    (cand : ∀ i≤d+b,s.fields (14*span ell M+i)=h.coeff i) (room : s.fieldSpace≤capacity ell M) :
    ∃ n y, DetPath P s y n ∧ y.pc=1690 ∧ y.status=.running ∧ productRegs y ell M d b ∧
      matrixSaved y ell M seq ∧ polySaved y ell M h ∧ (∀ i≤d+b,y.fields (14*span ell M+i)=h.coeff i) ∧
      (∀ j : Fin ell, y.fields (15*span ell M+j.val)=MPProcess.firstCombination seq h j) ∧
      y.fieldOps=s.fieldOps+2*(d+b+1)*ell ∧ y.fieldSpace≤capacity ell M := by
  let S:=span ell M
  have sl : 2*min M ell+4<S:=dm.rows_lt
  have ec : ell<S:=dm.cols_lt
  have nl : 0<min M ell:=lt_min dm.degree dm.cols
  have aff (j : ℕ) (hj : j<d+b+1) : 14*S+j*1<24*S ∧ (14*S+j*1<15*S ∨ 15*S+ell≤14*S+j*1) ∧ 14*S+j*1≠16*S := by omega
  have bff (i : ℕ) (hi : i<ell) (j : ℕ) (hj : j<d+b+1) :
      matrixAddr ell M+i*2+j*(2*ell)<24*S ∧
      (matrixAddr ell M+i*2+j*(2*ell)<15*S ∨ 15*S+ell≤matrixAddr ell M+i*2+j*(2*ell)) ∧
      matrixAddr ell M+i*2+j*(2*ell)≠16*S := by
    have v:=matrix_window (ell:=ell) (M:=M) (i:=j) (by omega) hi
    change matrixAddr ell M+2*(j*ell+i)<4*S at v
    rw [show j*(2*ell)=2*(j*ell) by ring]
    omega
  obtain ⟨n,y,trace,pcY,go,nt,vals,frm,fee,cap⟩:=
    row_stage P pairingPort 1660 1690 s loc pc live r.zero (capacity ell M) r.ow r.columns
      (r.buffer 6 (by decide)) r.matrix r.one r.stride r.two (r.buffer 7 (by decide)) (r.buffer 8 (by decide))
      room (by change 15*S+ell≤24*S; omega) (by change 16*S<24*S; omega)
      (by change 16*S<15*S ∨ 15*S+ell≤16*S; omega) aff bff
  refine ⟨n,y,trace,pcY,go,r.frame nt,?_,?_,?_,?_,fee,cap⟩
  · intro i hi j
    have mm:=matrix_window hi j.isLt
    change matrixAddr ell M+2*(i*ell+j.val)<4*S at mm
    exact (frm _ (Or.inl (by omega)) (by omega)).trans (mat i hi j)
  · intro i hi
    have hh:=poly_window dm (hp ▸ bd) hi
    change polyAddr ell M+2*i<6*S at hh
    exact (frm _ (Or.inl (by omega)) (by omega)).trans (gs i hi)
  · intro i hi
    exact (frm _ (Or.inl (by change 14*S+i<15*S; omega)) (by change 14*S+i≠16*S; omega)).trans (cand i hi)
  · intro j
    rw [vals _ j.isLt]
    unfold MPProcess.firstCombination
    rw [hp]
    apply Finset.sum_congr rfl
    intro i hi
    have ii:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp only [Nat.mul_one,cand i ii]
    rw [show matrixAddr ell M+j.val*2+i*(2*ell)=matrixAddr ell M+2*(i*ell+j.val) by ring,mat i (by omega) j]
end ANTLocal.Ch18.MPReal
