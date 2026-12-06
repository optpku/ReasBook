/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarGuard
import Mathlib.Tactic
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch18.MPScalar
variable {F : Type*} [Field F]

/-- The threshold's second Bézout bank is padded. Scan down to its genuine
leading coefficient, invert it and scale directly into the output prefix.
The temporary just below the bank is disjoint from both read/write streams. -/
def outputCode (ret : ℕ) : Program :=
  [.natAdd 40 4 2, .natSub 41 40 3,.natAdd 42 13 41,.branchFieldZero 42 84 86,
   .natSub 40 40 3,.jump 81,.natSub 43 13 3,.fieldInv 43 42,.natConst 41 0,
   .branchNatLt 41 40 90 94,.natAdd 42 13 41,.fieldMul 41 42 43,.natAdd 41 41 3,.jump 89,
   .natConst 0 0,.natAdd 1 40 2,.jump ret]

private def placed (P : Program) (ret : ℕ) : Prop :=
  ∀ i<17, P[80+i]?=(outputCode ret)[i]?

private structure frame (v : State F) (N Q : ℕ) : Prop where
  zero : v.naturals 2=0
  one : v.naturals 3=1
  span : v.naturals 4=N
  base : v.naturals 13=Q

private def bank (v : State F) (t : F[X]) (Q N : ℕ) :=
  ∀ i<N, v.fields (Q+i)=t.coeff i

private theorem scan_skip (P : Program) {ret N Q n cap : ℕ} (v : State F) (t : F[X])
    (fetch : placed P ret) (f : frame v N Q) (pc : v.pc=81) (live : v.status=.running)
    (width : v.naturals 40=n+1) (data : bank v t Q N) (nd : t.natDegree<n) (fit : n<N)
    (space : v.fieldSpace≤cap) (safe : Q+N≤cap) :
    let u := (step P)^[5] v
    u.pc=81 ∧ u.status=.running ∧ frame u N Q ∧ u.naturals 40=n ∧ bank u t Q N ∧
      u.fieldOps=v.fieldOps+1 ∧ u.fieldSpace≤cap := by
  have c1 : P[81]?=some (.natSub 41 40 3) := fetch 1 (by decide)
  have c2 : P[82]?=some (.natAdd 42 13 41) := fetch 2 (by decide)
  have c3 : P[83]?=some (.branchFieldZero 42 84 86) := fetch 3 (by decide)
  have c4 : P[84]?=some (.natSub 40 40 3) := fetch 4 (by decide)
  have c5 : P[85]?=some (.jump 81) := fetch 5 (by decide)
  have zero : v.fields (Q+n)=0 := (data n fit).trans (coeff_eq_zero_of_natDegree_lt nd)
  obtain ⟨r2,r3,r4,r13⟩ := f
  dsimp only
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  simp [step,pc,live,c1,c2,c3,c4,c5,r3,r13,width,nextNat,touch,zero]
  refine ⟨⟨?_,?_,?_,?_⟩,data,?_⟩
  all_goals try first | simpa using r2 | simpa using r3 | simpa using r4 | simpa using r13 | omega

private structure scaling (u : State F) (t : F[X]) (N Q w i : ℕ) : Prop where
  pc : u.pc=89
  live : u.status=.running
  registers : frame u N Q
  length : u.naturals 40=w
  index : u.naturals 41=i
  tmp : u.naturals 43=Q-1
  inv : u.fields (Q-1)=t.leadingCoeff⁻¹
  input : bank u t Q N
  output : ∀ k < i, u.fields k=t.coeff k*t.leadingCoeff⁻¹

private theorem scan_pivot (P : Program) {ret N Q cap : ℕ} (v : State F) (t : F[X])
    (fetch : placed P ret) (f : frame v N Q) (pc : v.pc=81) (live : v.status=.running)
    (width : v.naturals 40=t.natDegree+1) (data : bank v t Q N) (nz : t≠0)
    (fit : t.natDegree<N) (qpos : 0<Q) (space : v.fieldSpace≤cap) (safe : Q+N≤cap) :
    let u := (step P)^[6] v
    scaling u t N Q (t.natDegree+1) 0 ∧ u.fieldOps=v.fieldOps+2 ∧ u.fieldSpace≤cap := by
  have c1 : P[81]?=some (.natSub 41 40 3) := fetch 1 (by decide)
  have c2 : P[82]?=some (.natAdd 42 13 41) := fetch 2 (by decide)
  have c3 : P[83]?=some (.branchFieldZero 42 84 86) := fetch 3 (by decide)
  have c6 : P[86]?=some (.natSub 43 13 3) := fetch 6 (by decide)
  have c7 : P[87]?=some (.fieldInv 43 42) := fetch 7 (by decide)
  have c8 : P[88]?=some (.natConst 41 0) := fetch 8 (by decide)
  have pivot : v.fields (Q+t.natDegree)=t.leadingCoeff := (data _ fit).trans (coeff_natDegree)
  have nonzero := leadingCoeff_ne_zero.mpr nz
  have unit := nonzero.isUnit
  obtain ⟨r2,r3,r4,r13⟩ := f
  dsimp only
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  simp [step,pc,live,c1,c2,c3,c6,c7,c8,r3,r13,width,nextNat,nextField,touch,pivot,nonzero,unit]
  refine ⟨⟨rfl,rfl,⟨?_,?_,?_,?_⟩,?_,rfl,?_,?_,?_,?_⟩,?_⟩
  all_goals try first | simpa using r2 | simpa using r3 | simpa using r4 | simpa using r13 |
    simpa using width | solve | simp | omega
  intro i hi
  dsimp only
  rw [Function.update_of_ne (by omega : Q+i≠Q-1)]
  exact data i hi

private theorem emit (P : Program) {ret N Q w i cap : ℕ} (v : State F) (t : F[X])
    (fetch : placed P ret) (s : scaling v t N Q w i) (lt : i<w) (fit : w≤N) (dis : N<Q)
    (space : v.fieldSpace≤cap) (safe : Q+N≤cap) :
    let u := (step P)^[5] v
    scaling u t N Q w (i+1) ∧ u.fieldOps=v.fieldOps+1 ∧ u.fieldSpace≤cap := by
  have c9 : P[89]?=some (.branchNatLt 41 40 90 94) := fetch 9 (by decide)
  have c10 : P[90]?=some (.natAdd 42 13 41) := fetch 10 (by decide)
  have c11 : P[91]?=some (.fieldMul 41 42 43) := fetch 11 (by decide)
  have c12 : P[92]?=some (.natAdd 41 41 3) := fetch 12 (by decide)
  have c13 : P[93]?=some (.jump 89) := fetch 13 (by decide)
  obtain ⟨pc,live,⟨r2,r3,r4,r13⟩,length,idx,tmp,inv,input,out⟩ := s
  have cell := input i (lt_of_lt_of_le lt fit)
  dsimp only
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  simp [step,pc,live,c9,c10,c11,c12,c13,r3,r13,length,idx,tmp,nextNat,nextField,touch,lt,cell,inv]
  refine ⟨⟨rfl,rfl,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try first | simpa using r2 | simpa using r3 | simpa using r4 | simpa using r13 |
    simpa using length | simpa using tmp | solve | simp | omega
  · dsimp only; rw [Function.update_of_ne (by omega : Q-1≠i)]; exact inv
  · intro k hk
    dsimp only; rw [Function.update_of_ne (by omega : Q+k≠i)]; exact input k hk
  · intro k hk
    by_cases eq : k=i
    · subst k; simp
    · dsimp only; rw [Function.update_of_ne eq]; exact out k (by omega)
private theorem output_run (P : Program) {ret N Q cap : ℕ} (s : State F) (t : F[X])
    (fetch : placed P ret) (pc : s.pc=80) (live : s.status=.running)
    (f : frame s N Q) (data : bank s t Q N) (nz : t≠0)
    (fit : t.natDegree<N) (dis : N<Q) (room : s.fieldSpace≤cap) (safe : Q+N≤cap) :
    ∃ fuel, let u := (step P)^[fuel] s
      u.pc=ret ∧ u.status=.running ∧ u.naturals 0=0 ∧ u.naturals 1=t.natDegree+1 ∧
      (∀ k<t.natDegree+1, u.fields k=t.coeff k*t.leadingCoeff⁻¹) ∧
      u.fieldOps ≤ s.fieldOps+2*N+2 ∧ u.fieldSpace≤cap := by
  classical
  let d:=t.natDegree
  let w:=d+1
  have c0 : P[80]?=some (.natAdd 40 4 2) := fetch 0 (by decide)
  let a := step P s
  have header : a.pc=81 ∧ a.status=.running ∧ frame a N Q ∧ a.naturals 40=N ∧
      bank a t Q N ∧ a.fieldOps=s.fieldOps ∧ a.fieldSpace≤cap := by
    obtain ⟨r2,r3,r4,r13⟩ := f
    simp [a,step,pc,live,c0,r4,r2,nextNat]
    exact ⟨⟨by simpa using r2,by simpa using r3,by simpa using r4,by simpa using r13⟩,data,room⟩
  have down (gap : ℕ) (v : State F) (cursor : v.naturals 40=d+gap+1)
      (entry : v.pc=81) (active : v.status=.running) (ctl : frame v N Q)
      (inData : bank v t Q N) (len : d+gap<N) (sp : v.fieldSpace≤cap) :
      ∃ k, let u := (step P)^[k] v
        scaling u t N Q w 0 ∧ u.fieldOps≤v.fieldOps+gap+2 ∧ u.fieldSpace≤cap := by
    induction gap generalizing v with
    | zero =>
      obtain ⟨ready,charge,space⟩ := scan_pivot P v t fetch ctl entry active
        (by simpa [d] using cursor) inData nz fit (by omega) sp safe
      exact ⟨6,ready,by omega,space⟩
    | succ g ih =>
      let n:=d+g+1
      obtain ⟨ep,live',ctl',index,mem,ops,space⟩ := scan_skip P v t fetch ctl entry active
        (n:=n) (by rw [cursor]; dsimp [n]; omega) inData (by dsimp [n,d]; omega)
        (by dsimp [n]; omega) sp safe
      obtain ⟨ticks,ready,pay,room'⟩ := ih _ index ep live' ctl' mem (by omega) space
      refine ⟨ticks+5,?_⟩
      dsimp only
      rw [Function.iterate_add_apply]
      exact ⟨ready,by omega,room'⟩
  have up (n i : ℕ) (v : State F) (cursor : i+n=w) (ready : scaling v t N Q w i)
      (sp : v.fieldSpace≤cap) :
      ∃ k, let u := (step P)^[k] v
        scaling u t N Q w w ∧ u.fieldOps=v.fieldOps+n ∧ u.fieldSpace≤cap := by
    induction n generalizing v i with
    | zero =>
      have eq : i=w := by omega
      exact ⟨0,eq ▸ ready,by simp,sp⟩
    | succ n ih =>
      obtain ⟨next,ops,space⟩ := emit P v t fetch ready (by omega) (by dsimp [w,d]; omega) dis sp safe
      obtain ⟨ticks,done,fee,sp'⟩ := ih (i+1) _ (by omega) next space
      refine ⟨ticks+5,?_⟩
      dsimp only; rw [Function.iterate_add_apply]
      exact ⟨done,by omega,sp'⟩
  let gap:=N-w
  obtain ⟨ep,active,ctl,initWidth,mem,ops,sp⟩ := header
  have eqw : d+gap+1=N := by dsimp [gap,w,d]; omega
  obtain ⟨x,ready,fee,sp'⟩ := down gap a (initWidth.trans eqw.symm) ep active ctl mem (by omega) sp
  obtain ⟨y,done,cost,space⟩ := up w 0 _ (by omega) ready sp'
  let b := (step P)^[y] ((step P)^[x] a)
  have done' : scaling b t N Q w w := done
  have c9 : P[89]?=some (.branchNatLt 41 40 90 94) := fetch 9 (by decide)
  have c14 : P[94]?=some (.natConst 0 0) := fetch 14 (by decide)
  have c15 : P[95]?=some (.natAdd 1 40 2) := fetch 15 (by decide)
  have c16 : P[96]?=some (.jump ret) := fetch 16 (by decide)
  have finish : let u := (step P)^[4] b
      u.pc=ret ∧ u.status=.running ∧ u.naturals 0=0 ∧ u.naturals 1=w ∧
      (∀ k<w, u.fields k=t.coeff k*t.leadingCoeff⁻¹) ∧
      u.fieldOps=b.fieldOps ∧ u.fieldSpace≤cap := by
    dsimp only
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    simp [step,done'.pc,done'.live,c9,c14,c15,c16,done'.index,done'.length,done'.registers.zero,
      nextNat]
    exact ⟨done'.output,space⟩
  obtain ⟨ex,act,r0,r1,coeff,extra,extent⟩ := finish
  refine ⟨4+(y+(x+1)),?_⟩
  dsimp only
  rw [Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_one]
  refine ⟨ex,act,r0,r1,coeff,?_,extent⟩
  change ((step P)^[4] b).fieldOps ≤ s.fieldOps+2*N+2
  change b.fieldOps=_ at cost
  omega

/-- Fixed deterministic code for the scalar stage in Shoup §18.2. In
addition to finding the threshold it physically normalizes and returns the
right Bézout coefficient. A zero projection returns the polynomial one. -/
def scalarProgram : Program := thresholdProgram (outputCode 97 ++ [.halt])

attribute [local irreducible] run in
theorem scalarProgram_correct (z : ℕ → F) {M : ℕ} (hn : sequenceMinpoly (F := F) z≠0)
    (hb : (sequenceMinpoly (F := F) z).natDegree≤M) :
    let N:=2*M+1
    ComputesWithin scalarProgram (polynomialInput [] [(X : F[X])^(2*M), reversedSamples M z])
      ⟨[],polynomialCoefficients (sequenceMinpoly (F := F) z)⟩
      (1+(2*N)*(10*N)+2*N+2) (2*N+2+2*(N+1)) := by
  classical
  let N:=2*M+1
  let Q:=2*N+2+(N+1)
  let cap:=2*N+2+2*(N+1)
  let I:=polynomialInput [] [(X : F[X])^(2*M), reversedSamples M z]
  let tail:=outputCode 97 ++ [.halt]
  have loc : placed scalarProgram 97 := by
    intro i hi
    rw [scalarProgram,thresholdProgram_continuation _ i (by change i<18; omega),
      List.getElem?_append_left (by exact hi)]
  have stop : scalarProgram[97]?=some .halt := by
    exact (thresholdProgram_continuation tail 17 (by decide)).trans (by rfl)
  obtain ⟨start,t,pc,live,_,degree,eq,regs,mem,old,oldRoom⟩ :=
    threshold_reaches_continuation tail z hn hb
  let s:=run scalarProgram I start
  have data : bank s t Q N := fun i hi ↦ mem i (Nat.lt_succ_of_lt hi)
  have nonzero : t≠0 := fun tz ↦ hn (by simpa [tz] using eq.symm)
  obtain ⟨n,outPc,outLive,r0,r1,bytes,fee,room⟩ := output_run scalarProgram s t loc pc live
    ⟨regs.1,regs.2.1,regs.2.2.1,regs.2.2.2⟩ data nonzero (by change t.natDegree<N; dsimp [N]; omega) (by change N<Q; dsimp [Q]; omega)
    (cap:=cap) oldRoom (by dsimp [cap,Q]; omega)
  let y := (step scalarProgram)^[n] s
  have clock : run scalarProgram I (start+n) = y :=
    ANTLocal.Ch17.InverseTerminal.run_then_iterate_inverse _ _ _ _
  have halted : run scalarProgram I (start+n+1) = {y with status:=.done, fieldSpace:=Nat.max y.fieldSpace (y.naturals 1)} := by
    rw [run]
    rw [clock]
    change y.pc=97 at outPc
    change y.status=.running at outLive
    simp [step,outLive,outPc,stop]
  have nd : (sequenceMinpoly (F := F) z).natDegree=t.natDegree := by
    rw [←eq,natDegree_mul_leadingCoeff_self_inv]
  have answer : (readOutput y).fields=polynomialCoefficients (sequenceMinpoly (F := F) z) := by
    apply List.ext_getElem
    · simp [readOutput,polynomialCoefficients,nd,show y.naturals 1=t.natDegree+1 from r1]
    · intro i hi hj
      simp only [readOutput,polynomialCoefficients,List.getElem_ofFn]
      have hik : i<t.natDegree+1 := by simpa [readOutput,show y.naturals 1=t.natDegree+1 from r1] using hi
      change y.fields i = (sequenceMinpoly (F := F) z).coeff i
      rw [←eq,coeff_mul_C]
      exact bytes i hik
  refine ⟨start+n+1,_,_,⟨?_,?_,rfl,rfl⟩,?_,?_⟩
  · rw [halted]
  · rw [halted]
    apply congrArg₂ Output.mk
    · simp [readOutput,show y.naturals 0=0 from r0]
    · exact answer
  · rw [halted]
    change y.fieldOps≤1+(2*N)*(10*N)+2*N+2
    change s.fieldOps≤1+(2*N)*(10*N) at old
    change y.fieldOps≤s.fieldOps+2*N+2 at fee
    omega
  · rw [halted]
    change max y.fieldSpace (y.naturals 1) ≤ cap
    change y.fieldSpace≤cap at room
    exact max_le room (by rw [show y.naturals 1=t.natDegree+1 from r1]; dsimp [cap,N]; omega)

end ANTLocal.Ch18.MPScalar
