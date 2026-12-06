/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BlockTrial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Exercise_17_9_1

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.LocalEvaluate
open ANTLocal.Computation ANTLocal.Computation.FieldRAM Polynomial
open ANTLocal.Ch20.B2Machine ANTLocal.Ch20.FrobeniusMachine.IPTInput

/-- Save the field order and modulus width, compute its binary logarithm,
run the parity-dispatched splitter, then return its dense residue. -/
def evaluate : Program :=
  [.natConst 139 1, .natConst 138 2, .natSub 120 1 139,
   .natAdd 135 0 136, .natMod 137 0 138, .natAdd 140 0 136,
   .branchNatLt 140 138 10 7, .natDiv 140 140 138,
   .natAdd 136 136 139, .jump 6] ++ splitTestCode 10 264 ++
  [.natConst 50 0, .natAdd 49 123 50, .natAdd 51 120 50,
   .natConst 0 0, .natAdd 1 120 50] ++ copyBankCode 269 ++ [.halt]

private theorem fetchSplit (i : ℕ) (hi : i < 254) :
    evaluate[10+i]?=(splitTestCode 10 264)[i]? := by
  unfold evaluate
  rw [List.getElem?_append_left (by simp [splitTestCode_length,copyBankCode];omega),
    List.getElem?_append_left (by simp [splitTestCode_length,copyBankCode];omega),
    List.getElem?_append_left (by simp [splitTestCode_length];omega),
    List.getElem?_append_right (by simp)]
  simp

private theorem fetchCopy (i : ℕ) (hi : i < 8) :
    evaluate[269+i]?=(copyBankCode 269)[i]? := by
  unfold evaluate
  rw [List.getElem?_append_left (by simp [splitTestCode_length,copyBankCode];omega),
    List.getElem?_append_right (by simp [splitTestCode_length])]
  simp [splitTestCode_length]

private def Keep {F : Type*} (s z : State F) : Prop :=
  z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.naturals 120=s.naturals 120 ∧
  z.naturals 135=s.naturals 135 ∧ z.naturals 137=s.naturals 137

private structure LogEntry {F : Type*} (s : State F) (n a : ℕ) : Prop where
  pc : s.pc=6
  live : s.status=.running
  one : s.naturals 139=1
  two : s.naturals 138=2
  current : s.naturals 140=n
  acc : s.naturals 136=a

attribute [local irreducible] run evaluate

private theorem log_loop {F : Type*} [Field F] (input : Input F)
    (n a t : ℕ) (atLoop : LogEntry (run evaluate input t) n a) :
    ∃ u, let z := run evaluate input u
         z.pc=10 ∧ z.status=.running ∧ z.naturals 136=a+Nat.log 2 n ∧
           Keep (run evaluate input t) z := by
  have f6 : evaluate[6]?=some (.branchNatLt 140 138 10 7) := by unfold evaluate; rfl
  have f7 : evaluate[7]?=some (.natDiv 140 140 138) := by unfold evaluate; rfl
  have f8 : evaluate[8]?=some (.natAdd 136 136 139) := by unfold evaluate; rfl
  have f9 : evaluate[9]?=some (.jump 6) := by unfold evaluate; rfl
  induction n using Nat.strong_induction_on generalizing a t with
  | h n ih =>
    let s := run evaluate input t
    by_cases low : n<2
    · have e : run evaluate input (t+1)={s with pc:=10} := by
        rw [run]; simp [step,s,atLoop.pc,atLoop.live,f6,atLoop.current,atLoop.two,low]
      refine ⟨t+1,?_⟩
      dsimp only
      rw [e]
      exact ⟨rfl,atLoop.live,by change s.naturals 136=_; rw [Nat.log_of_lt low,Nat.add_zero]; exact atLoop.acc,
        rfl,rfl,rfl,rfl,rfl⟩
    · let s₁ : State F := {s with pc:=7}
      let s₂ := nextNat s₁ 140 (n/2)
      let s₃ := nextNat s₂ 136 (a+1)
      let s₄ : State F := {s₃ with pc:=6}
      have e : run evaluate input (t+4)=s₄ := by
        simp only [run]
        simp [s₄,s₃,s₂,s₁,s,step,nextNat,atLoop.pc,atLoop.live,f6,f7,f8,f9,
          atLoop.current,atLoop.acc,atLoop.two,atLoop.one,low]
      have en : LogEntry (run evaluate input (t+4)) (n/2) (a+1) := by
        rw [e]
        exact ⟨rfl,atLoop.live,atLoop.one,atLoop.two,by simp [s₄,s₃,s₂,nextNat], by simp [s₄,s₃,nextNat]⟩
      obtain ⟨u,up,ul,ua,uf,uo,uw,uq,ub⟩ := ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (a+1) _ en
      have sz := Nat.log_div_base (b:=2) (n:=n)
      have pos := Nat.log_pos (b:=2) (n:=n) (by decide) (by omega)
      refine ⟨u,up,ul,by omega,?_,?_,?_,?_,?_⟩
      all_goals rw [e] at *
      · exact uf
      · exact uo
      · exact uw
      · exact uq
      · exact ub

private theorem padded_decode {F : Type*} [Field F] (p : F[X]) (k : ℕ)
    (hk : p.natDegree < k) :
    polynomialOfList (List.ofFn (fun i : Fin k => p.coeff i.val)) = p := by
  ext j
  rw [polynomialOfList, finsetSum_coeff]
  simp only [List.length_ofFn, coeff_monomial]
  by_cases hj : j < k
  · rw [Finset.sum_eq_single j]
    · simp [List.getElem?_ofFn, hj]
    · intro i _ hi; simp [hi, ne_comm]
    · simp [hj]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
    intro i hi
    have hji : i ≠ j := by have := Finset.mem_range.mp hi; omega
    simp [hji, ne_comm]

private theorem padded_coeff {F : Type*} [Field F] (p : F[X]) (j : ℕ) :
    ((polynomialCoefficients p)[j]?).getD 0 = p.coeff j := by
  by_cases hj : j < p.natDegree+1
  · simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos hj,Option.getD_some]
  · simp only [polynomialCoefficients,List.getElem?_ofFn,dif_neg hj,Option.getD_none,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]

private theorem start {F : Type*} [Field F] [Fintype F] (h beta : F[X]) :
    let q := Fintype.card F
    let e := h.natDegree
    let inp := polynomialInput [q] [h,beta]
    let z := run evaluate inp 6
    LogEntry z q 0 ∧ z.naturals 120=e ∧ z.naturals 135=q ∧ z.naturals 137=q%2 ∧
      z.fields=(initial inp).fields ∧ z.fieldOps=0 := by
  have f0 : evaluate[0]?=some (.natConst 139 1) := by unfold evaluate; rfl
  have f1 : evaluate[1]?=some (.natConst 138 2) := by unfold evaluate; rfl
  have f2 : evaluate[2]?=some (.natSub 120 1 139) := by unfold evaluate; rfl
  have f3 : evaluate[3]?=some (.natAdd 135 0 136) := by unfold evaluate; rfl
  have f4 : evaluate[4]?=some (.natMod 137 0 138) := by unfold evaluate; rfl
  have f5 : evaluate[5]?=some (.natAdd 140 0 136) := by unfold evaluate; rfl
  dsimp only
  simp only [run]
  simp [step,initial,polynomialInput,f0,f1,f2,f3,f4,f5,nextNat,LogEntry.mk]

private theorem output_setup {F : Type*} [Field F] (inp : Input F) (t e : ℕ)
    (pc : (run evaluate inp t).pc=264) (live : (run evaluate inp t).status=.running)
    (width : (run evaluate inp t).naturals 120=e) (trace : (run evaluate inp t).naturals 123=3*e+1) :
    let z := run evaluate inp (t+5)
    z.pc=269 ∧ z.status=.running ∧ z.naturals 49=3*e+1 ∧ z.naturals 50=0 ∧
      z.naturals 51=e ∧ z.naturals 0=0 ∧ z.naturals 1=e ∧
      z.fields=(run evaluate inp t).fields ∧ z.fieldOps=(run evaluate inp t).fieldOps := by
  have f0 : evaluate[264]?=some (.natConst 50 0) := by unfold evaluate; rfl
  have f1 : evaluate[265]?=some (.natAdd 49 123 50) := by unfold evaluate; rfl
  have f2 : evaluate[266]?=some (.natAdd 51 120 50) := by unfold evaluate; rfl
  have f3 : evaluate[267]?=some (.natConst 0 0) := by unfold evaluate; rfl
  have f4 : evaluate[268]?=some (.natAdd 1 120 50) := by unfold evaluate; rfl
  dsimp only
  simp only [run]
  simp [step,pc,live,f0,f1,f2,f3,f4,nextNat,width,trace]

theorem evaluate_correct {F : Type*} [Field F] [Fintype F] (h beta : F[X])
    (hm : h.Monic) (hp : 0<h.natDegree) (bound : beta.degree<h.degree) :
    ∃ out : Output F, polynomialOutput out (((splitter F).comp beta)%ₘh) ∧
      ANTLocal.Ch17.Fast.OperationsWithin evaluate (polynomialInput [Fintype.card F] [h,beta]) out
        (9*(h.natDegree:ℝ)^2*Nat.size (Fintype.card F)) := by
  let q := Fintype.card F
  let e := h.natDegree
  let inp := polynomialInput [q] [h,beta]
  let value := ((splitter F).comp beta)%ₘh
  have bsmall : beta.natDegree<e := by
    by_cases bz : beta=0
    · simpa [bz,e] using hp
    · exact natDegree_lt_natDegree bz bound
  have vsmall : value.natDegree<e := natDegree_modByMonic_lt _ hm (by intro hh; simp [hh] at hp)
  obtain ⟨at6,e6,q6,par6,f6,o6⟩ := start h beta
  obtain ⟨u,pu,lu,logu,fu,ou,eu,qu,paru⟩ := log_loop inp q 0 6 at6
  have fields : (run evaluate inp u).fields=(initial inp).fields := fu.trans f6
  have fieldInput : inp.fields=polynomialCoefficients h ++ polynomialCoefficients beta := by
    simp [inp,polynomialInput]
  have lenH : (polynomialCoefficients h).length=e+1 := by simp [polynomialCoefficients,e]
  have lenB : (polynomialCoefficients beta).length=beta.natDegree+1 := by simp [polynomialCoefficients]
  have valid : SplitTestStart (run evaluate inp u) 10 e q h beta := by
    refine ⟨pu,lu,eu.trans e6,qu.trans q6,?_,paru.trans par6,?_,?_,?_⟩
    · rw [logu,Nat.zero_add,log_eq_size_sub_one (show 0<q from Fintype.card_pos)]
    · intro i hi
      rw [fields]
      change (inp.fields[i]?).getD 0 = _
      rw [fieldInput,List.getElem?_append_left (by rwa [lenH])]
      exact padded_coeff _ _
    · intro i hi
      rw [fields]
      change (inp.fields[e+1+i]?).getD 0 = _
      rw [fieldInput,List.getElem?_append_right (by rw [lenH];omega),lenH]
      simpa using padded_coeff beta i
    · intro i low _
      rw [fields]
      change (inp.fields[i]?).getD 0 = _
      rw [List.getElem?_eq_none (by rw [fieldInput,List.length_append,lenB,lenH];omega)]
      rfl
  let v := u+splitTestFuel e q
  have tested : SplitTestResult (run evaluate inp u) (run evaluate inp v) 264 e q h value :=
    splitTest_correct evaluate inp u 10 264 e h beta hp hm rfl bsmall fetchSplit valid
  obtain ⟨pcS,liveS,r49,r50,r51,r0,r1,Fset,Oset⟩ :=
    output_setup inp v e tested.pc tested.live tested.ports.width tested.ports.trace
  let w := v+5+2+6*e+1
  obtain ⟨pcC,liveC,opC,_,frameC,copyC,_⟩ := copyBank_correct fetchCopy (v+5) (3*e+1) 0 e
    (Or.inr (by omega)) pcS liveS r49 r50 r51
  have ff : evaluate[277]?=some .halt := by unfold evaluate; rfl
  have stop : run evaluate inp (w+1)={run evaluate inp w with
      status:=.done
      fieldSpace:=max (run evaluate inp w).fieldSpace ((run evaluate inp w).naturals 1)} := by
    rw [run]
    simp [step,show (run evaluate inp w).pc=277 from pcC,liveC,ff,w]
  let z := run evaluate inp (w+1)
  have z0 : z.naturals 0=0 := by
    change (run evaluate inp (w+1)).naturals 0=_
    rw [stop]
    exact (frameC _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r0
  have z1 : z.naturals 1=e := by
    change (run evaluate inp (w+1)).naturals 1=_
    rw [stop]
    exact (frameC _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans r1
  have fieldsZ (i : ℕ) (hi : i<e) : z.fields i=value.coeff i := by
    change (run evaluate inp (w+1)).fields i=_
    rw [stop]
    have eq := copyC i hi
    rw [Nat.zero_add,Fset] at eq
    exact eq.trans (tested.result _ hi)
  have out : polynomialOutput (readOutput z) value := by
    constructor
    · simp [readOutput,z0]
    · have eq : (readOutput z).fields=List.ofFn (fun i : Fin e => value.coeff i.val) := by
        apply List.ext_getElem
        · simp [readOutput,z1]
        · intro j hj _
          simp only [readOutput,List.length_ofFn,z1] at hj
          simp [readOutput,fieldsZ j hj]
      rw [eq]
      exact padded_decode _ _ vsmall
  refine ⟨readOutput z,out,w+1,z.fieldOps,z.fieldSpace,⟨?_,rfl,rfl,rfl⟩,?_⟩
  · rw [stop]
  · have charge := tested.charge
    change (z.fieldOps:ℝ) ≤ _
    have opZ : z.fieldOps=(run evaluate inp v).fieldOps := by
      change (run evaluate inp (w+1)).fieldOps=_
      rw [stop]
      exact opC.trans Oset
    rw [opZ]
    have ops : (run evaluate inp u).fieldOps=0 := ou.trans o6
    rw [ops,Nat.zero_add] at charge
    exact_mod_cast charge

end ANTLocal.Ch20.Berlekamp.LocalEvaluate
