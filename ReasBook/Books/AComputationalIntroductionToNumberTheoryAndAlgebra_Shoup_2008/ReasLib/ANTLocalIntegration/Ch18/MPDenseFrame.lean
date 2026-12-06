/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPDenseRows
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPDenseRows
import Mathlib.Tactic.IntervalCases
@[expose] public section
open ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch18.MPDense
set_option maxHeartbeats 1600000 in
/-- The multi-row kernel preserves the caller's stored dimensions and polynomial widths. -/
theorem rows_run_framed {F : Type*} [Ring F] (P : Program) (e ret : ℕ) (s : State F)
    {L R A B U V W dst tmp cap : ℕ} (loc : RowsPlaced P e ret)
    (regs : MatrixRegs s L R A B U V W dst tmp) (pc : s.pc=e) (live : s.status=.running)
    (ix : s.naturals 11=0) (room : s.fieldSpace≤cap) (outroom : dst+R≤cap)
    (tmpRoom : tmp<cap) (tmpApart : tmp<dst ∨ dst+R≤tmp)
    (coeffs : ∀ j<L, A+j*U<cap ∧ (A+j*U<dst ∨ dst+R≤A+j*U) ∧ A+j*U≠tmp)
    (data : ∀ i<R, ∀ j<L, B+i*W+j*V<cap ∧ (B+i*W+j*V<dst ∨ dst+R≤B+i*W+j*V) ∧ B+i*W+j*V≠tmp) :
    let z := (step P)^[(7*L+10)*R+1] s
    z.pc=ret ∧ z.status=.running ∧
      (∀ k, k≠1 → k≠2 → k≠3 → k≠7 → k≠11 → z.naturals k=s.naturals k) ∧
      (∀ i<R, z.fields (dst+i) = ∑ j ∈ Finset.range L, s.fields (A+j*U)*s.fields (B+i*W+j*V)) ∧
      (∀ a, (a<dst ∨ dst+R≤a) → a≠tmp → z.fields a=s.fields a) ∧
      z.fieldOps=s.fieldOps+2*L*R ∧ z.fieldSpace≤cap := by
  classical
  have inner : Placed P (e+7) (e+14) := by
    intro i hi
    interval_cases i <;> first
      | exact loc 7 (by decide)
      | exact loc 8 (by decide)
      | exact loc 9 (by decide)
      | exact loc 10 (by decide)
      | exact loc 11 (by decide)
      | exact loc 12 (by decide)
      | exact loc 13 (by decide)
  let ticks := 7*L+10
  let state := fun i ↦ (step P)^[ticks*i] s
  have loop (i : ℕ) (hi : i≤R) :
      let z := state i
      MatrixRegs z L R A B U V W dst tmp ∧ z.pc=e ∧ z.status=.running ∧ z.naturals 11=i ∧
      (∀ k, k≠1 → k≠2 → k≠3 → k≠7 → k≠11 → z.naturals k=s.naturals k) ∧
      (∀ k<i, z.fields (dst+k)= ∑ j ∈ Finset.range L, s.fields (A+j*U)*s.fields (B+k*W+j*V)) ∧
      (∀ a, (a<dst ∨ dst+i≤a) → a≠tmp → z.fields a=s.fields a) ∧
      z.fieldOps=s.fieldOps+2*L*i ∧ z.fieldSpace≤cap := by
    induction i with
    | zero => simpa [state] using (show MatrixRegs s L R A B U V W dst tmp ∧ s.pc=e ∧ s.status=.running ∧ s.naturals 11=0 ∧ s.fieldSpace≤cap from ⟨regs,pc,live,ix,room⟩)
    | succ i ih =>
      have ilt : i<R := hi
      obtain ⟨r,pos,lv,atI,oldRegs,values,frame,ops,sp⟩ := ih (Nat.le_of_lt ilt)
      let x := state i
      let a := (step P)^[7] x
      let b := (step P)^[7*L+1] a
      let z := (step P)^[2] b
      have arr : dst+i<cap := by omega
      obtain ⟨ra,ca,zero,fa,na,opa,spa⟩ := matrix_prepare P e ret x loc r pos lv atI ilt arr sp
      have da (j : ℕ) (hj : j<L) : A+j*U<cap ∧ A+j*U≠dst+i ∧ A+j*U≠tmp := by
        obtain ⟨bound,disj,ne⟩ := coeffs j hj
        exact ⟨bound,by omega,ne⟩
      have db (j : ℕ) (hj : j<L) : B+i*W+j*V<cap ∧ B+i*W+j*V≠dst+i ∧ B+i*W+j*V≠tmp := by
        obtain ⟨bound,disj,ne⟩ := data i ilt j hj
        exact ⟨bound,by omega,ne⟩
      obtain ⟨pb,lb,valb,fb,nb,opb,spb⟩ :=
        dot_run P _ _ a inner ra ca (by omega) spa arr tmpRoom da db
      change ∀ r, _ → _ → _ → b.naturals r=a.naturals r at nb
      change ∀ r, _ → _ → _ → _ → a.naturals r=x.naturals r at na
      change x.naturals 11=i at atI
      have bi : b.naturals 11=i := (nb 11 (by decide) (by decide) (by decide)).trans
        ((na 11 (by decide) (by decide) (by decide) (by decide)).trans atI)
      have bo : b.naturals 6=1 := (nb 6 (by decide) (by decide) (by decide)).trans ra.one
      obtain ⟨pz,lz,iz,nz,fz,opz,spz⟩ := matrix_advance P e ret b loc pb lb bi bo
      have eq : state (i+1) = z := by
        change (step P)^[ticks*(i+1)] s = _
        rw [show ticks*(i+1)=2+((7*L+1)+(7+ticks*i)) by dsimp [ticks]; ring,
          Function.iterate_add_apply (step P) 2,
          Function.iterate_add_apply (step P) (7*L+1),
          Function.iterate_add_apply (step P) 7]
      dsimp only
      rw [eq]
      have keep (k : ℕ) (h1 : k≠1) (h2 : k≠2) (h3 : k≠3) (h7 : k≠7) (h11 : k≠11) :
          z.naturals k=x.naturals k := (nz k h11).trans ((nb k h1 h2 h3).trans (na k h1 h2 h3 h7))
      refine ⟨r.of_frame keep,pz,lz,iz,?_,?_,?_,?_,?_⟩
      · intro k h1 h2 h3 h7 h11
        exact (keep k h1 h2 h3 h7 h11).trans (oldRegs k h1 h2 h3 h7 h11)
      · intro k hk
        change z.fields (dst+k)=_
        rw [show z.fields=b.fields from fz]
        by_cases hki : k=i
        · subst k
          rw [valb,zero,zero_add]
          apply Finset.sum_congr rfl
          intro j hj
          have jlt := Finset.mem_range.mp hj
          obtain ⟨_,disA,ntA⟩ := coeffs j jlt
          obtain ⟨_,disB,ntB⟩ := data i ilt j jlt
          rw [fa _ (da j jlt).2.1,fa _ (db j jlt).2.1,
            frame _ (by omega) ntA,frame _ (by omega) ntB]
        · have diff : dst+k ≠ dst+i := by omega
          rw [fb _ diff (by omega),fa _ diff,values k (by omega)]
      · intro k apart nt
        have diff : k≠dst+i := by omega
        rw [show z.fields=b.fields from fz, fb _ diff nt,fa _ diff]
        exact frame _ (by omega) nt
      · change z.fieldOps=_
        have hh : z.fieldOps=s.fieldOps+2*L*i+2*L := opz.trans (opb.trans (by rw [opa,ops]))
        simpa [Nat.mul_succ,Nat.add_assoc] using hh
      · exact spz ▸ spb
  obtain ⟨r,p,l,i,nat,vals,fs,ops,sp⟩ := loop R le_rfl
  have f0 : P[e]? = some (.branchNatLt 11 10 (e+1) ret) := by simpa [rowsCode] using loc 0 (by decide)
  have terminal : (step P)^[(7*L+10)*R+1] s = {state R with pc := ret} := by
    rw [Function.iterate_succ_apply']
    change step P (state R) = _
    simp [step,l,p,f0,i,r.outer]
  dsimp only
  rw [terminal]
  exact ⟨rfl,l,nat,vals,fs,ops,sp⟩

end ANTLocal.Ch18.MPDense
