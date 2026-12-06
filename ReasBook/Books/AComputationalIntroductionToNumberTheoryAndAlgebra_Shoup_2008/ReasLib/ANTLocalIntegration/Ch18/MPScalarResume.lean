/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundFront
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarCall
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Handoff
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F] [Fintype F]

theorem scalar_resume {P : Program} (ell M : ℕ) (seq : ℕ → Fin ell → F) (g : F[X])
    (t : ℕ → F) (K : ℕ) (st b : State F) (ctx : roundData st ell M seq g)
    (safe : P.all (writesBelow 512)=true) (fit : 4*K+4≤span ell M)
    (un : sequenceMinpoly (F:=F) t≠0) (ub : (sequenceMinpoly (F:=F) t).natDegree≤K)
    {n : ℕ} (pb : DetPath P st b n) (kn : ℕ → ℕ) (kf : ℕ → F)
    (init : Banked 1024 1536 (24*span ell M) kn kf
      (FieldRAM.initial (polynomialInput [] [(X:F[X])^(2*K),MPScalar.reversedSamples K t])) {b with fieldOps:=0})
    (nsb : ∀ j,151≤j → Odd j → b.naturals j=st.naturals j)
    (fsb : ∀ j,b.fields (oddCell j)=st.fields (oddCell j))
    (code : Placed P 1024 (bankCode 1024 1536 MPScalar.scalarProgram)) :
    ∃ k c, DetPath P b c k ∧ c.pc=1536 ∧ c.status=.running ∧ roundData c ell M seq g ∧
      c.naturals 2=(sequenceMinpoly (F:=F) t).natDegree+1 ∧
      (∀ i≤(sequenceMinpoly (F:=F) t).natDegree,c.fields (2*i)=(sequenceMinpoly (F:=F) t).coeff i) ∧
      c.fieldOps≤b.fieldOps+(1+(2*(2*K+1))*(10*(2*K+1))+2*(2*K+1)+2) := by
  let S:=span ell M
  obtain ⟨_,c,path,atC,lc,_,width,coeff,knC,kfC,feeC,capC⟩:=
    MPScalar.scalar_call P 1024 1536 (24*S) t K un ub b code kn kf init
  have keep (j : ℕ) (lo : 151≤j) (hj : Odd j) : c.naturals j=st.naturals j := by
    obtain ⟨i,val⟩:=hj
    have eq : j=oddCell i:=by dsimp [oddCell]; omega
    have low : 3 ≤ i:=by dsimp [oddCell] at eq; omega
    rw [eq,knC i low,←init.keptNat i low]
    exact nsb _ (eq ▸ lo) ⟨i,rfl⟩
  have cells (i : ℕ) : c.fields (oddCell i)=st.fields (oddCell i):=
    (kfC i).trans ((init.keptField i).symm.trans (fsb i))
  have small : c.fieldSpace≤capacity ell M:=by
    change c.fieldSpace≤24*S
    change 4*K+4≤S at fit
    exact capC.trans (max_le le_rfl (by omega))
  refine ⟨_,c,path,atC,lc,⟨ctx.ports.frame (fun j hj _ od _ ↦ keep j hj od),
    (keep 159 (by decide) (by decide)).trans ctx.degree,?_,?_,small,path_memory (pb.trans path) ctx.mem,?_⟩,
    width,coeff,feeC⟩
  · intro i hi j
    have ix : matrixAddr ell M+2*(i*ell+j.val)=oddCell (S+(i*ell+j.val)):=by
      change 2*S+1+2*(i*ell+j.val)=2*(S+(i*ell+j.val))+1; omega
    rw [ix,cells,←ix,ctx.matrix i hi j]
  · intro i hi
    have ix : polyAddr ell M+2*i=oddCell (2*S+i):=by
      change 4*S+1+2*i=2*(2*S+i)+1; omega
    rw [ix,cells,←ix,ctx.poly i hi]
  · intro j hj; exact (deep_regs (pb.trans path) safe hj).trans (ctx.cleanNat j hj)
end ANTLocal.Ch18.MPReal
