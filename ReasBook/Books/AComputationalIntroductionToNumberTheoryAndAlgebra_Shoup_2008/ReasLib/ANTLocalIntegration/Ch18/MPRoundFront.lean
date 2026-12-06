/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundInit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPFilterArchive
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.RandomLift
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.EqualDegreeOutput
open ANTLocal.Ch19 ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RIP
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F] [Fintype F]

/-- Invariant used on entry to a fresh projection and again at the next
cycle. The candidate is specified semantically by its stored coefficients. -/
structure roundData (s : State F) (ell M : ℕ) (seq : ℕ → Fin ell → F) (g : F[X]) : Prop where
  ports : env s ell M
  degree : s.naturals 159=g.natDegree
  matrix : matrixSaved s ell M seq
  poly : polySaved s ell M g
  limit : s.fieldSpace≤capacity ell M
  mem : FiniteMemory s
  cleanNat : ∀ j,512≤j → s.naturals j=0

structure frontPlacement (P : Program) : Prop where
  sample : Placed P 64 sampleCode
  project : Placed P 80 (rowStage projectionPort 80 112)
  filter : Placed P 112 rawFilter
  reverse : Placed P 144 reverseCode

/-- Starting with the source checkpoint, a fresh uniform projection is
available after the sampler. Its actual deterministic continuation computes
and reverses the entire required residual before entering scalar recovery. -/
theorem front_sample {P : Program} (place : frontPlacement P) (safe : P.all (writesBelow 512)=true) (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (g : F[X]) (s : State F) (ctx : roundData s ell M seq g) (pc : s.pc=64)
    (lv : s.status=.running) (dm : dimensions ell M) (dg : g.natDegree≤min M ell)
    (v : Fin ell → F) :
    let a:=sampled M s v
    let K:=min M ell-g.natDegree
    let z:=MPScalar.recurrence g (filteredSeq v seq)
    ∃ n y, DetPath P a y n ∧ y.pc=176 ∧ y.status=.running ∧ roundData y ell M seq g ∧
      y.naturals 199=K ∧
      (∀ i<2*K, y.fields (filterAddr ell M+2*i)=(MPScalar.reversedSamples K z).coeff i) ∧
      y.fieldOps=s.fieldOps+2*ell*(2*min M ell)+2*(g.natDegree+1)*(2*K) := by
  dsimp only
  let a:=sampled M s v
  have sample:=sample_law P ell M s 0 place.sample pc lv ctx.ports
  have mema : FiniteMemory a := by
    have word : (a,0+ell)∈(advance P (3+(4*ell+3)) (PMF.pure (s,0))).support := by
      rw [sample]; apply (PMF.mem_support_map_iff ..).2
      exact ⟨v,PMF.mem_support_uniformOfFintype _,rfl⟩
    apply FiniteMemory.countedAdvance P _ _ word
    intro x hx
    have eq : x=(s,0):=by simpa using hx
    rw [eq]; exact ctx.mem
  obtain ⟨spos,sl,rs,ns,ms,gs,inputs,os,cap⟩:=
    sample_properties ell M s seq g v lv ctx.ports ctx.matrix ctx.poly dg dm ctx.limit
  obtain ⟨n,b,pb,pcB,lvB,rb,nb,mb,gb,projected,ob,cb⟩:=
    project_saved P a ell M seq v g dg dm place.project spos sl rs ms gs inputs cap
  have atdeg : b.naturals 159=g.natDegree:=(nb _ (by decide)).trans ((ns _ (by decide)).trans ctx.degree)
  obtain ⟨m,c,pc',pcC,lvC,rc,dc,kc,rlen,glen,mc,gc,filtered,oc,cc⟩:=
    filter_saved P b ell M seq (filteredSeq v seq) g dg dm place.filter pcB lvB rb atdeg mb gb projected cb
  obtain ⟨t,y,py,pcY,lvY,ny,filt,fr,oy,cy⟩:=
    reverse_filter P c ell M (MPScalar.recurrence g (filteredSeq v seq)) _ dm (Nat.sub_le ..)
      place.reverse pcC lvC rc rlen filtered cc
  have route:=pb.trans (pc'.trans py)
  have mY : matrixSaved y ell M seq := by
    intro i hi j
    have b:=matrix_window hi j.isLt
    exact (fr _ (by unfold filterAddr; omega)).trans (mc i hi j)
  have gY : polySaved y ell M g := by
    intro i hi
    have b:=poly_window dm dg hi
    exact (fr _ (by unfold filterAddr; omega)).trans (gc i hi)
  have nY (j : ℕ) (hh : 512≤j) : y.naturals j=0 := by
    exact (deep_regs route safe hh).trans ((ns _ (by omega)).trans (ctx.cleanNat j hh))
  refine ⟨_,y,route,pcY,lvY,⟨rc.frame (fun j hj _ _ _ ↦ ny j (by omega)),(ny _ (by decide)).trans dc,
    mY,gY,cy,path_memory route mema,nY⟩,(ny _ (by decide)).trans kc,filt,?_⟩
  rw [oy,oc,ob,show a.fieldOps=s.fieldOps from os]
end ANTLocal.Ch18.MPReal
