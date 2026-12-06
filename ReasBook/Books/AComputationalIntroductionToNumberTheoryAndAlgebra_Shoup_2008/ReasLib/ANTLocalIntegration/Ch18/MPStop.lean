/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPResidualUpdate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPDenseRows

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch18.MPDense
namespace ANTLocal.Ch18.MPScalar
variable {F : Type*} [Field F]

/-- Scan an actual output vector for the first nonzero coordinate. -/
def stopCode (e yes no : ℕ) : Program :=
  [.branchNatLt 72 73 (e+1) yes,.branchFieldZero 72 (e+2) no,.natAdd 72 72 74,.jump e]

open scoped Classical in
theorem stop_scan (P : Program) (e yes no : ℕ) (s : State F) (A n cap : ℕ)
    (loc : ∀ i<4, P[e+i]?=(stopCode e yes no)[i]?)
    (pc : s.pc=e) (lv : s.status=.running) (addr : s.naturals 72=A)
    (endAddr : s.naturals 73=A+n) (one : s.naturals 74=1) (room : s.fieldSpace≤cap) (valid : A+n≤cap) :
    ∃ ticks, let z := (step P)^[ticks] s
      z.pc=(if ∀ i<n, s.fields (A+i)=0 then yes else no) ∧ z.status=.running ∧
      z.fields=s.fields ∧ (∀ j, j≠72 → z.naturals j=s.naturals j) ∧
      z.fieldOps≤s.fieldOps+n ∧ z.fieldSpace≤cap := by
  classical
  have c0 : P[e]?=some (.branchNatLt 72 73 (e+1) yes) := by simpa [stopCode] using loc 0 (by decide)
  have c1 : P[e+1]?=some (.branchFieldZero 72 (e+2) no) := loc 1 (by decide)
  have c2 : P[e+2]?=some (.natAdd 72 72 74) := loc 2 (by decide)
  have c3 : P[e+3]?=some (.jump e) := loc 3 (by decide)
  induction n generalizing A s with
  | zero =>
    refine ⟨1,?_⟩
    simp [step,pc,lv,addr,endAddr,c0,room]
  | succ n ih =>
    have cond : A<A+(n+1) := by omega
    by_cases hz : s.fields A=0
    · let v:=(step P)^[4] s
      have advance : v.pc=e ∧ v.status=.running ∧ v.naturals 72=A+1 ∧
          v.naturals 73=(A+1)+n ∧ v.naturals 74=1 ∧ v.fieldSpace≤cap ∧ v.fields=s.fields ∧
          (∀ j, j≠72 → v.naturals j=s.naturals j) ∧ v.fieldOps=s.fieldOps+1 := by
        dsimp only [v]; simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
        simp [step,pc,lv,addr,endAddr,one,c0,c1,c2,c3,cond,hz,nextNat,touch]
        exact ⟨by omega,by omega,fun j h ↦ Function.update_of_ne h ..⟩
      obtain ⟨ep,live,idx,lim,one',space,fld,nats,charge⟩ := advance
      obtain ⟨k,ex,live',ff,nn,fee,cap'⟩ := ih v (A+1) ep live idx lim one' space (by omega)
      have iff : (∀ i<n+1, s.fields (A+i)=0) ↔ (∀ i<n, v.fields (A+1+i)=0) := by
        rw [fld]
        constructor
        · intro h i hi
          rw [show A+1+i=A+(i+1) by omega]; apply h; omega
        · intro h i hi
          cases i with
          | zero => simpa using hz
          | succ i => rw [show A+(i+1)=A+1+i by omega]; exact h i (by omega)
      refine ⟨k+4,?_⟩
      dsimp only; rw [Function.iterate_add_apply]
      exact ⟨ex.trans (if_congr iff.symm rfl rfl),live',ff.trans fld,
        fun j h ↦ (nn j h).trans (nats j h),by change ((step P)^[k] v).fieldOps≤_; omega,cap'⟩
    · have failed : ¬∀ i<n+1, s.fields (A+i)=0 := fun h ↦ hz (by simpa using h 0 (by omega))
      refine ⟨2,?_⟩
      dsimp only; simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [if_neg failed]
      simp [step,pc,lv,c0,c1,addr,endAddr,cond,hz,touch]
      omega

/-- Transposed row-major access computes every coordinate of the source
stopping test without transposing the saved matrix. Stride S = 2 addresses
a matrix kept in odd memory across protected scalar calls. -/
theorem pairing_rows (P : Program) (entry ret : ℕ) (s : State F) {ell : ℕ}
    (seq : ℕ → Fin ell → F) (g : F[X]) (A B stride D tmp cap : ℕ) (loc : RowsPlaced P entry ret)
    (regs : MatrixRegs s (g.natDegree+1) ell A B 1 (ell*stride) stride D tmp)
    (pc : s.pc=entry) (live : s.status=.running) (ix : s.naturals 11=0)
    (room : s.fieldSpace≤cap) (outroom : D+ell≤cap)
    (apart : tmp<D ∨ D+ell≤tmp) (scratch : tmp<cap)
    (ag : ∀ j≤g.natDegree, s.fields (A+j)=g.coeff j ∧ A+j<cap ∧ (A+j<D ∨ D+ell≤A+j) ∧ A+j≠tmp)
    (mat : ∀ i : Fin ell, ∀ j≤g.natDegree,
      let a:=B+i.val*stride+j*(ell*stride)
      s.fields a=seq j i ∧ a<cap ∧ (a<D ∨ D+ell≤a) ∧ a≠tmp) :
    let y := (step P)^[(7*(g.natDegree+1)+10)*ell+1] s
    y.pc=ret ∧ y.status=.running ∧ (∀ i : Fin ell, y.fields (D+i.val)=MPProcess.firstCombination seq g i) ∧
    (∀ k, (k<D ∨ D+ell≤k) → k≠tmp → y.fields k=s.fields k) ∧
    y.fieldOps=s.fieldOps+2*(g.natDegree+1)*ell ∧ y.fieldSpace≤cap := by
  obtain ⟨pc',live',cells,frame,charge,space⟩ := rows_run P entry ret s loc regs pc live ix room outroom
    scratch apart (fun j hj ↦ by simpa using (ag j (by omega)).2) (fun i hi j hj ↦ (mat ⟨i,hi⟩ j (by omega)).2)
  refine ⟨pc',live',?_,frame,charge,space⟩
  intro i
  rw [cells i i.isLt]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have lj := Finset.mem_range.mp hj
  simp only [Nat.mul_one,(ag j (by omega)).1,(mat i j (by omega)).1]

end ANTLocal.Ch18.MPScalar
