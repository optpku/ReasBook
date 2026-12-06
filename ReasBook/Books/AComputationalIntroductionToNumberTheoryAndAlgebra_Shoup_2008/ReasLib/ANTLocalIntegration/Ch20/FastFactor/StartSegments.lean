/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentCycle
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TrialPorts
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B1Machine ANTLocal.Ch20.Berlekamp.B2Machine

def firstPlan (k : SegmentKind) : List BankPair :=
  [(18,785),(21,787),(match k with | .norm => 22 | .trace => 93,788)]

theorem initial_segments {F : Type*} [Field F] [Fintype F] (k : SegmentKind) (f a : F[X])
    (hm : f.Monic) (hd : 1 < f.natDegree) (sm : a.natDegree < f.natDegree) :
    k.Represents f (AdjoinRoot.mk f a) 1 (((X^(Fintype.card F))%ₘf),a) ∧
    k.Represents f (AdjoinRoot.mk f a) 0 (X,k.start) := by
  constructor
  · refine ⟨degree_modByMonic_lt _ hm,degree_lt_degree sm,?_,?_⟩
    · simp only [AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),map_pow,AdjoinRoot.mk_X,pow_one]
    · cases k <;> simp [SegmentKind.value,traceAt,normAt]
  · refine ⟨degree_lt_degree (by simpa using hd),?_,?_,?_⟩
    · apply degree_lt_degree;cases k <;> simp [SegmentKind.start] <;> omega
    · simp
    · cases k <;> simp [SegmentKind.start,SegmentKind.value,traceAt,normAt]

set_option maxRecDepth 8192 in
/-- Install one-step Frobenius/sample data and the trace-zero or norm-one initial pair
in the persistent rows. -/
theorem start_segments_run {F : Type*} [Field F] (kind : SegmentKind) (P : Program)
    (e src p h q : ℕ) (f a : F[X]) (s : State F) (hd : 1 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (hp : 9*f.natDegree+3 ≤ p)
    (pc : s.pc=e) (live : s.status=.running) (L : SegmentLayout s src p h)
    (r : PowerRegs s f.natDegree q 0) (banks : PowerBanks s f.natDegree f X ((X^q)%ₘf))
    (prod : s.naturals 93=6*f.natDegree+1) (zero : s.naturals ctlZero=0) (one : s.naturals ctlOne=1)
    (seed : ∀ j < f.natDegree,s.fields (p+5*(h*h)+j)=a.coeff j)
    (blank : ∀ i, p ≤ i → i < p+8*(h*h) → (i < p+5*(h*h) ∨ p+5*(h*h)+f.natDegree ≤ i) →
      s.fields i=0)
    (loc : Placed P e (bankPlanCode e (firstPlan kind))) :
    ∃ ticks z, DetPath P s z ticks ∧
      SegmentLoopAt z (e+27) src p h f (((X^q)%ₘf),a) (X,kind.start) ∧
      (∀ i, i < p → z.fields i=s.fields i) ∧
      (∀ i, 753 < i → z.naturals i=s.naturals i) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)) := by
  let d := f.natDegree
  let w := h*h
  change 1 < d at hd;change d ≤ w at fits;change 9*d+3 ≤ p at hp
  let atReg := match kind with | .norm => 22 | .trace => 93
  let addr := match kind with | .norm => 2*d+1 | .trace => 6*d+1
  have addrR : s.naturals atReg=addr := by cases kind <;> first | exact prod | exact r.one
  have lowAddr : addr+d ≤ p := by cases kind <;> dsimp [addr] <;> omega
  have ok : ValidBankPlan s.naturals d (firstPlan kind) := by
    intro ab hab; change ab ∈ [(18,785),(21,787),(atReg,788)] at hab
    simp at hab
    rcases hab with eq|eq|eq
    · subst ab;exact ⟨by decide,by decide,.inl (by simp only [r.acc,L.one₁];dsimp only [d,w] at *;omega)⟩
    · subst ab;exact ⟨by decide,by decide,.inl (by simp only [r.base,L.cur₁];dsimp only [d,w] at *;omega)⟩
    · subst ab;refine ⟨by cases kind <;> decide,by change PreservedBankReg 788; decide,.inl ?_⟩
      change s.naturals atReg+d ≤ s.naturals 788;rw [addrR,L.cur₂];omega
  obtain ⟨t,z,path,here,go,regs,mem,fee,room⟩ := bank_plan_run P e d s.naturals (firstPlan kind) s loc
    pc live (fun _ _ => rfl) r.width zero one ok
  have eq : z.fields=copiedCells addr (p+7*w) d
      (copiedCells (d+1) (p+6*w) d (copiedCells (3*d+1) (p+4*w) d s.fields)) := by
    change z.fields=copiedCells (s.naturals atReg) (s.naturals 788) d
      (copiedCells (s.naturals 21) (s.naturals 787) d (copiedCells (s.naturals 18) (s.naturals 785) d s.fields)) at mem
    simpa only [addrR,L.cur₂,L.cur₁,L.one₁,r.acc,r.base] using mem
  have before (i) (hi : i < p+4*w) : z.fields i=s.fields i := by
    rw [eq];repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
  have cleared (j) (hj : j < 2*d) : s.fields (6*d+1+j)=0 := by
    by_cases lt : j < d
    · rw [show 6*d+1+j=5*d+1+(d+j) by omega];exact banks.workZero _ (by omega)
    · rw [show 6*d+1+j=7*d+1+(j-d) by omega];exact banks.outZero _ (by omega)
  have highRegs (i) (hi : 753 < i) : z.naturals i=s.naturals i := regs i (by
    simp only [PreservedBankReg,moveSrc,moveDst,moveCount];omega)
  refine ⟨t,z,path,⟨⟨here,go,?_,(regs _ (by decide)).trans zero,(regs _ (by decide)).trans one,?_,?_⟩,
    L.keep highRegs,⟨?_,?_,?_,?_,?_,?_⟩⟩,fun i hi => before i (by omega),highRegs,fee,?_⟩
  · exact ⟨(regs _ (by decide)).trans r.width,(regs _ (by decide)).trans r.acc,
      (regs _ (by decide)).trans r.work,(regs _ (by decide)).trans r.scratch,
      (regs _ (by decide)).trans r.base,(regs _ (by decide)).trans prod⟩
  · intro j hj;change j < d at hj
    exact (before _ (by omega)).trans (banks.modulus j (by omega))
  · intro j hj;change j < 2*d at hj;change z.fields (6*d+1+j)=_
    exact (before _ (by omega)).trans (cleared j hj)
  · intro j hj;change j < d at hj;change z.fields (p+4*w+j)=_
    rw [eq,copiedCells_skip _ _ _ _ _ (by omega),copiedCells_skip _ _ _ _ _ (by omega),copiedCells_hit _ _ _ _ _ hj]
    exact banks.acc j hj
  · intro j hj;change j < d at hj;change z.fields (p+5*w+j)=_
    rw [eq];repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
    exact seed j hj
  · intro j hj;change j < d at hj;change z.fields (p+6*w+j)=_
    rw [eq,copiedCells_skip _ _ _ _ _ (by omega),copiedCells_hit _ _ _ _ _ hj,copiedCells_skip _ _ _ _ _ (by omega)]
    exact banks.base j hj
  · intro j hj;change j < d at hj;change z.fields (p+7*w+j)=_
    rw [eq,copiedCells_hit _ _ _ _ _ hj];repeat rw [copiedCells_skip _ _ _ _ _ (by omega)]
    cases kind with
    | norm => exact banks.unit j hj
    | trace => exact (cleared j (by omega)).trans (coeff_zero j).symm
  · intro j lo hi;change j < w at hi
    exact (before _ (by omega)).trans (blank _ (by omega) (by change p+j < p+8*w;omega) (.inl (by omega)))
  · intro j lo hi;change j < w at hi;change z.fields (p+2*w+j)=_
    exact (before _ (by omega)).trans (blank _ (by omega) (by change p+2*w+j < p+8*w;omega) (.inl (by omega)))
  · change z.fieldSpace ≤ max s.fieldSpace
        (max (max (s.naturals 18+d) (s.naturals 785+d)) (max (max (s.naturals 21+d) (s.naturals 787+d))
        (max (max (s.naturals atReg+d) (s.naturals 788+d)) 0))) at room
    rw [r.acc,r.base,L.one₁,L.cur₁,L.cur₂,addrR] at room
    exact room.trans (by dsimp only [d,w] at *;omega)

end ANTLocal.Ch20.FastFactor
end
