/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundBack
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPPhysicalDecode
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F] [Fintype F]
open scoped Classical

/-- Follow the actual equality test to the restart or the final coefficient
output. Both paths retain a decodable copy of the mathematical result. -/
theorem after_scalar {P : Program} (cfg : backPlacement P) (safe : P.all (writesBelow 512)=true)
    (ell M : ℕ) (seq : ℕ → Fin ell → F) (hn : sequenceMinpoly (F:=F) seq≠0)
    (ind : LinearIndependent F (fun i : Fin (sequenceMinpoly (F:=F) seq).natDegree ↦ seq i.val))
    (g u : F[X]) (gm : g≠0) (um : u≠0) (dm : dimensions ell M)
    (bd : g.natDegree+u.natDegree≤min M ell) (hm : (g*u).Monic) (div : g*u∣sequenceMinpoly (F:=F) seq)
    (s : State F) (dc : ℕ) (pc : s.pc=1536) (lv : s.status=.running) (ctx : roundData s ell M seq g)
    (uw : s.naturals 2=u.natDegree+1) (uc : ∀ i≤u.natDegree,s.fields (2*i)=u.coeff i) :
    let d:=g.natDegree
    let b:=u.natDegree
    ∃ n y, DetPath P s y n ∧ reachable ell M seq (y,dc) ∧
      decode ell M (y,dc)=⟨g*u,decide (MPProcess.firstCombination seq (g*u)=0)⟩ ∧
      y.fieldOps≤s.fieldOps+2*(d+1)*(d+b+1)+2*(d+b+1)*ell+ell := by
  classical
  dsimp only
  let h:=g*u
  let d:=g.natDegree
  let b:=u.natDegree
  have hp : h.natDegree=d+b:=natDegree_mul gm um
  obtain ⟨_,a,pa,pos,al,r,m0,g0,coeff,ops,cap⟩:=
    product_to_test cfg ell M seq g u gm um dm bd s pc lv ctx.ports ctx.degree uw uc ctx.matrix ctx.poly ctx.limit
  by_cases stopped : MPProcess.firstCombination seq h=0
  · have test : MPProcess.firstCombination seq (g*u)=0:=stopped
    rw [if_pos test] at pos
    obtain ⟨_,y,py,done,regs,degree,far,out,fee,space⟩:=
      emit_candidate P a h hp dm bd r cfg.output cfg.done pos al cap coeff
    have route:=pa.trans py
    have hGood : h=sequenceMinpoly (F:=F) seq:=MPProcess.firstCombination_stop_correct seq h hn ind hm div stopped
    have new : roundData y ell M seq h := by
      refine ⟨regs,degree.trans hp.symm,?_,?_,space,path_memory route ctx.mem,?_⟩
      · intro i hi j
        have slack:=dm.rows_lt
        exact (far _ (by unfold matrixAddr; omega)).trans (m0 i hi j)
      · intro i hi
        have slack:=dm.rows_lt
        exact (far _ (by unfold polyAddr; omega)).trans (g0 i hi)
      · intro j hj; exact (deep_regs route safe hj).trans (ctx.cleanNat j hj)
    have check : outputSpec (sequenceMinpoly (F:=F) seq) (FieldRAM.readOutput y):=by
      rw [out,hGood]; exact ⟨rfl,rfl⟩
    refine ⟨_,y,route,⟨h,new,hm,div,Or.inr ⟨done,hGood,check⟩⟩,?_,fee.trans_le ops⟩
    have a1:=decode_polynomial ell M seq h y dc new
    have a2 : (decode ell M (y,dc)).stopped=true:=by simp [decode,done]
    cases eq : decode ell M (y,dc) with
    | mk p q => rw [eq] at a1 a2; simpa only [MPProcess.State.mk.injEq,decide_eq_true_eq.mpr test] using And.intro a1 a2
  · have test : ¬ MPProcess.firstCombination seq (g*u)=0:=stopped
    rw [if_neg test] at pos
    obtain ⟨_,y,py,again,go,regs,degree,flds,fee,space⟩:=retry_candidate P a r cfg.retry pos al
    have route:=pa.trans py
    have new : roundData y ell M seq h :=
      ⟨regs,degree.trans hp.symm,(fun i hi j ↦ (congrFun flds _).trans (m0 i hi j)),
       (fun i hi ↦ (congrFun flds _).trans (g0 i hi)),space.trans_le cap,path_memory route ctx.mem,
       fun j hj ↦ (deep_regs route safe hj).trans (ctx.cleanNat j hj)⟩
    refine ⟨_,y,route,⟨h,new,hm,div,Or.inl ⟨again,go⟩⟩,?_,fee.trans_le ops⟩
    have a1:=decode_polynomial ell M seq h y dc new
    have a2 : (decode ell M (y,dc)).stopped=false:=by simp [decode,go]
    cases eq : decode ell M (y,dc) with
    | mk p q => rw [eq] at a1 a2; simpa only [MPProcess.State.mk.injEq,decide_eq_false_iff_not.mpr test] using And.intro a1 a2
end ANTLocal.Ch18.MPReal
