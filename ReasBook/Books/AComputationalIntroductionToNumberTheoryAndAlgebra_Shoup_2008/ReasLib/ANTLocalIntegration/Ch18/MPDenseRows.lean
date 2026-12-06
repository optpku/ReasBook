/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPDenseDot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
@[expose] public section
open ANTLocal.Computation.FieldRAM
namespace ANTLocal.Ch18.MPDense

/-- Execute a family of strided dot products. The caller chooses the row
and column address strides in the original row-major field input. -/
def rowsCode (e ret : ℕ) : Program :=
  [.branchNatLt 11 10 (e+1) ret, .natConst 1 0, .natAdd 2 19 1, .natMul 3 11 12,
   .natAdd 3 3 13, .natAdd 7 14 11, .fieldConst 7 0] ++ dotCode (e+7) (e+14) ++
  [.natAdd 11 11 6, .jump e]

def RowsPlaced (P : Program) (e ret : ℕ) : Prop := ∀ i<16, P[e+i]?=(rowsCode e ret)[i]?

structure MatrixRegs (s : State F) (L R A B U V W dst tmp : ℕ) : Prop where
  inner : s.naturals 0=L
  outer : s.naturals 10=R
  coeffBase : s.naturals 19=A
  dataBase : s.naturals 13=B
  coeffStride : s.naturals 4=U
  innerStride : s.naturals 5=V
  outerStride : s.naturals 12=W
  output : s.naturals 14=dst
  scratch : s.naturals 8=tmp
  unit : s.naturals 6=1

private theorem matrix_prepare {F : Type*} [Ring F] (P : Program) (e ret : ℕ) (s : State F)
    {L R A B U V W dst tmp i cap : ℕ} (loc : RowsPlaced P e ret)
    (regs : MatrixRegs s L R A B U V W dst tmp) (pc : s.pc=e) (live : s.status=.running)
    (ix : s.naturals 11=i) (hi : i<R) (hd : dst+i<cap) (space : s.fieldSpace≤cap) :
    let z := (step P)^[7] s
    Params z L U V (dst+i) tmp ∧ Cursor z (e+7) 0 A (B+i*W) U V ∧
      z.fields (dst+i)=0 ∧ (∀ a, a≠dst+i → z.fields a=s.fields a) ∧
      (∀ r, r≠1 → r≠2 → r≠3 → r≠7 → z.naturals r=s.naturals r) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace≤cap := by
  obtain ⟨l,r,a,b,u,v,w,d,t,o⟩ := regs
  have c0 : P[e]?=some (.branchNatLt 11 10 (e+1) ret) := by simpa [rowsCode] using loc 0 (by decide)
  have c1 : P[e+1]?=some (.natConst 1 0) := loc 1 (by decide)
  have c2 : P[e+2]?=some (.natAdd 2 19 1) := loc 2 (by decide)
  have c3 : P[e+3]?=some (.natMul 3 11 12) := loc 3 (by decide)
  have c4 : P[e+4]?=some (.natAdd 3 3 13) := loc 4 (by decide)
  have c5 : P[e+5]?=some (.natAdd 7 14 11) := loc 5 (by decide)
  have c6 : P[e+6]?=some (.fieldConst 7 0) := loc 6 (by decide)
  dsimp only
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  simp [step,pc,live,ix,r,hi,a,b,w,d,c0,c1,c2,c3,c4,c5,c6,nextField,nextNat,touch,Nat.add_assoc]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals try (first | assumption | rfl | (solve | simp [* ,Nat.add_comm]))
  · intro a h
    simp [Function.update_of_ne h]
  · intro k h1 h2 h3 h7
    simp [Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h7]
  · omega

private theorem matrix_advance {F : Type*} [Ring F] (P : Program) (e ret : ℕ) (s : State F)
    {i : ℕ} (loc : RowsPlaced P e ret) (pc : s.pc=e+14) (live : s.status=.running)
    (ix : s.naturals 11=i) (one : s.naturals 6=1) :
    let z := (step P)^[2] s
    z.pc=e ∧ z.status=.running ∧ z.naturals 11=i+1 ∧ (∀ r, r≠11 → z.naturals r=s.naturals r) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have c14 : P[e+14]?=some (.natAdd 11 11 6) := loc 14 (by decide)
  have c15 : P[e+15]?=some (.jump e) := loc 15 (by decide)
  dsimp only
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  simp [step,pc,live,ix,one,c14,c15,nextNat,Nat.add_assoc]
  intro r hr
  simp [Function.update_of_ne hr]

private theorem MatrixRegs.of_frame {s t : State F} {L R A B U V W dst tmp : ℕ}
    (h : MatrixRegs s L R A B U V W dst tmp)
    (f : ∀ r, r≠1 → r≠2 → r≠3 → r≠7 → r≠11 → t.naturals r=s.naturals r) :
    MatrixRegs t L R A B U V W dst tmp := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor <;> rw [f _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;> assumption

set_option maxHeartbeats 1600000 in
/-- Row-wise projection and column-wise halt testing use this same instruction
block, with the address strides supplied by the caller. -/
theorem rows_run {F : Type*} [Ring F] (P : Program) (e ret : ℕ) (s : State F)
    {L R A B U V W dst tmp cap : ℕ} (loc : RowsPlaced P e ret)
    (regs : MatrixRegs s L R A B U V W dst tmp) (pc : s.pc=e) (live : s.status=.running)
    (ix : s.naturals 11=0) (room : s.fieldSpace≤cap) (outroom : dst+R≤cap)
    (tmpRoom : tmp<cap) (tmpApart : tmp<dst ∨ dst+R≤tmp)
    (coeffs : ∀ j<L, A+j*U<cap ∧ (A+j*U<dst ∨ dst+R≤A+j*U) ∧ A+j*U≠tmp)
    (data : ∀ i<R, ∀ j<L, B+i*W+j*V<cap ∧ (B+i*W+j*V<dst ∨ dst+R≤B+i*W+j*V) ∧ B+i*W+j*V≠tmp) :
    let z := (step P)^[(7*L+10)*R+1] s
    z.pc=ret ∧ z.status=.running ∧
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
      (∀ k<i, z.fields (dst+k)= ∑ j ∈ Finset.range L, s.fields (A+j*U)*s.fields (B+k*W+j*V)) ∧
      (∀ a, (a<dst ∨ dst+i≤a) → a≠tmp → z.fields a=s.fields a) ∧
      z.fieldOps=s.fieldOps+2*L*i ∧ z.fieldSpace≤cap := by
    induction i with
    | zero => simpa [state] using (show MatrixRegs s L R A B U V W dst tmp ∧ s.pc=e ∧ s.status=.running ∧ s.naturals 11=0 ∧ s.fieldSpace≤cap from ⟨regs,pc,live,ix,room⟩)
    | succ i ih =>
      have ilt : i<R := hi
      obtain ⟨r,pos,lv,atI,values,frame,ops,sp⟩ := ih (Nat.le_of_lt ilt)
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
      refine ⟨r.of_frame keep,pz,lz,iz,?_,?_,?_,?_⟩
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
  obtain ⟨r,p,l,i,vals,fs,ops,sp⟩ := loop R le_rfl
  have f0 : P[e]? = some (.branchNatLt 11 10 (e+1) ret) := by simpa [rowsCode] using loc 0 (by decide)
  have terminal : (step P)^[(7*L+10)*R+1] s = {state R with pc := ret} := by
    rw [Function.iterate_succ_apply']
    change step P (state R) = _
    simp [step,l,p,f0,i,r.outer]
  dsimp only
  rw [terminal]
  exact ⟨rfl,l,vals,fs,ops,sp⟩

end ANTLocal.Ch18.MPDense
