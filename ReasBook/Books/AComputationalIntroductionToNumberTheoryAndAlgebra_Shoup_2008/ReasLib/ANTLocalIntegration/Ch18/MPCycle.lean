/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPCompleteTape
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPPhysicalCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarResume
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Handoff
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F] [Fintype F]

/-- Complete physical suffix for each sampled word. The checked output
implements the exact source transition, and the bound already includes
all the coordinates drawn at the beginning of this iteration. -/
theorem sample_tail {P : Program} (place : placements P) (safe : P.all (writesBelow 512)=true)
    (ell M : ℕ) (seq : ℕ → Fin ell → F) (g : F[X]) (s : State F) (dc : ℕ)
    (dm : dimensions ell M) (hn : sequenceMinpoly (F:=F) seq≠0)
    (hb : (sequenceMinpoly (F:=F) seq).natDegree≤M)
    (ind : LinearIndependent F (fun i : Fin (sequenceMinpoly (F:=F) seq).natDegree ↦ seq i.val))
    (ctx : roundData s ell M seq g) (gm : g.Monic) (gd : g∣sequenceMinpoly (F:=F) seq)
    (pc : s.pc=64) (lv : s.status=.running) (v : Fin ell → F) :
    ∃ n y, DetPath P (sampled M s v) y n ∧ reachable ell M seq (y,dc+ell) ∧
      decode ell M (y,dc+ell)=successor ell seq g v ∧
      y.fieldOps+ell ≤ s.fieldOps+512*M*ell := by
  classical
  let N:=min M ell
  let φ:=sequenceMinpoly (F:=F) seq
  let z:=filteredSeq v seq
  let t:=MPScalar.recurrence g z
  let u:=sequenceMinpoly (F:=F) t
  let K:=N-g.natDegree
  let S:=span ell M
  have hN : φ.natDegree≤N:=(MPProcess.usable_degree_bound seq hb ind).1
  have dg : g.natDegree≤N:=(natDegree_le_of_dvd gd hn).trans hN
  have pd : sequenceMinpoly (F:=F) z∣φ:=MPProcess.projection_minpoly_dvd seq v
  have pn : sequenceMinpoly (F:=F) z≠0:=fun h ↦ hn (by simpa [h] using pd)
  obtain ⟨un,ub,_⟩:=MPScalar.residual_extent z g φ hn N hN gm gd pd
  have update : g*u=normalizedLCM g (sequenceMinpoly (F:=F) z):=MPScalar.residual_lcm z g gm pn
  obtain ⟨hMon,hDiv⟩:=MPProcess.normalizedLCM_invariant hn gd pd
  rw [←update] at hMon hDiv
  have both : g.natDegree+u.natDegree≤N := by
    rw [←natDegree_mul gm.ne_zero un]; exact (natDegree_le_of_dvd hDiv hn).trans hN
  obtain ⟨_,a,pa,pos,go,ra,ka,filter,feeA⟩:=
    front_sample place.first safe ell M seq g s ctx pc lv dm dg v
  obtain ⟨_,b,kn,kf,pb,init,nsb,fsb,feeB,capB⟩:=
    scalar_prepare P 176 1024 1536 S K a t place.scalarIn pos go ra.ports.size ka ra.ports.zero ra.ports.one
      dm.size (by have := dm.scalar_room; change 4*(min M ell-g.natDegree)+4≤span ell M; omega)
      ra.limit ra.mem ra.cleanNat filter
  have fit : 4*K+4≤span ell M:=by have:=dm.scalar_room; dsimp [K,N]; omega
  obtain ⟨_,c,pc',atC,lc,rc,width,coeff,feeC⟩:=
    scalar_resume ell M seq g t K a b ra safe fit un ub pb kn kf init nsb fsb place.scalarRun
  obtain ⟨_,y,py,ry,dy,charge⟩:=after_scalar place.last safe ell M seq hn ind g u gm.ne_zero un dm both
    hMon hDiv c (dc+ell) atC lc rc width coeff
  refine ⟨_,y,pa.trans (pb.trans (pc'.trans py)),ry,?_,?_⟩
  · rw [dy]
    unfold successor
    rw [update]
  · have smallCost:=round_cost ell M g.natDegree u.natDegree dm.cols dm.degree both
    change y.fieldOps≤c.fieldOps+2*(g.natDegree+1)*(g.natDegree+u.natDegree+1)+
      2*(g.natDegree+u.natDegree+1)*ell+ell at charge
    change c.fieldOps≤b.fieldOps+(1+(2*(2*K+1))*(10*(2*K+1))+2*(2*K+1)+2) at feeC
    change b.fieldOps≤a.fieldOps+2*K+1 at feeB
    change a.fieldOps=s.fieldOps+2*ell*(2*N)+2*(g.natDegree+1)*(2*K) at feeA
    change 2*ell*(2*N)+2*(g.natDegree+1)*(2*K)+(2*K+1)+
      (1+(2*(2*K+1))*(10*(2*K+1))+2*(2*K+1)+2)+2*(g.natDegree+1)*(g.natDegree+u.natDegree+1)+
      2*(g.natDegree+u.natDegree+1)*ell+ell+ell≤512*M*ell at smallCost
    omega
end ANTLocal.Ch18.MPReal
