/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPResidualUpdate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPDenseRows
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch18.MPDense
namespace ANTLocal.Ch18.MPScalar
variable {F : Type*} [Field F]

/-- A single increasing-address inner-product loop can multiply two
polynomials. The left coefficient bank is reversed, the right has a zero
prefix as long as the degree of the left input. -/
theorem product_window (g u : F[X]) (i : ℕ) :
    (∑ j ∈ Finset.range (g.natDegree+1), g.coeff (g.natDegree-j) *
      (if g.natDegree ≤ i+j then u.coeff (i+j-g.natDegree) else 0)) = (g*u).coeff i := by
  classical
  let d := g.natDegree
  change (∑ j ∈ Finset.range (d+1), _) = _
  rw [← Finset.sum_range_reflect]
  conv_rhs => arg 1; arg 1; rw [g.as_sum_range]
  rw [Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j≤d := by exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel]
  rw [show g.natDegree-(d-j)=j from Nat.sub_sub_self hle]
  by_cases hi : j ≤ i
  · rw [if_pos (by omega)]
    rw [show i+(d-j)-d=i-j by omega]
    conv_rhs => arg 2; rw [show i=(i-j)+j by omega]
    rw [coeff_monomial_mul]
  · rw [if_neg (by omega),mul_zero]
    rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg hi,mul_zero]

/-- Physical dense loop for all 2(M-deg g) filtered samples. Bank addresses
and measured field charges refer to the same running state. -/
theorem residual_rows (P : Program) (entry ret : ℕ) (s : State F) (z : ℕ → F) (g : F[X])
    (M A B D tmp cap : ℕ) (degree : g.natDegree≤M) (loc : RowsPlaced P entry ret)
    (regs : MatrixRegs s (g.natDegree+1) (2*(M-g.natDegree)) A B 1 1 1 D tmp)
    (pc : s.pc=entry) (live : s.status=.running) (ix : s.naturals 11=0)
    (room : s.fieldSpace≤cap) (outroom : D+2*(M-g.natDegree)≤cap)
    (apart : tmp<D ∨ D+2*(M-g.natDegree)≤tmp) (scratch : tmp<cap)
    (ag : ∀ j≤g.natDegree, s.fields (A+j)=g.coeff j ∧ A+j<cap ∧
      (A+j<D ∨ D+2*(M-g.natDegree)≤A+j) ∧ A+j≠tmp)
    (bz : ∀ k<2*M, s.fields (B+k)=z k ∧ B+k<cap ∧
      (B+k<D ∨ D+2*(M-g.natDegree)≤B+k) ∧ B+k≠tmp) :
    let y := (step P)^[(7*(g.natDegree+1)+10)*(2*(M-g.natDegree))+1] s
    y.pc=ret ∧ y.status=.running ∧
    (∀ i<2*(M-g.natDegree), y.fields (D+i)=recurrence g z i) ∧
    (∀ k, (k<D ∨ D+2*(M-g.natDegree)≤k) → k≠tmp → y.fields k=s.fields k) ∧
    y.fieldOps=s.fieldOps+2*(g.natDegree+1)*(2*(M-g.natDegree)) ∧ y.fieldSpace≤cap := by
  obtain ⟨pc',live',cells,frame,charge,space⟩ := rows_run P entry ret s loc regs pc live ix room outroom
    scratch apart (fun j hj ↦ by simpa using (ag j (by omega)).2) (fun i hi j hj ↦ by
      simpa [Nat.add_assoc] using (bz (i+j) (by omega)).2)
  refine ⟨pc',live',?_,frame,charge,space⟩
  intro i hi
  rw [cells i hi]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have lj := Finset.mem_range.mp hj
  simp only [Nat.mul_one,Nat.add_assoc,(ag j (by omega)).1,(bz (i+j) (by omega)).1]

/-- The operand layout is chosen so every output coefficient of g*u is
written in ordinary increasing order, ready for the source's stop test. -/
theorem product_rows (P : Program) (entry ret : ℕ) (s : State F) (g u : F[X])
    (A B D tmp cap : ℕ) (loc : RowsPlaced P entry ret)
    (regs : MatrixRegs s (g.natDegree+1) (g.natDegree+u.natDegree+1) A B 1 1 1 D tmp)
    (pc : s.pc=entry) (live : s.status=.running) (ix : s.naturals 11=0)
    (room : s.fieldSpace≤cap) (outroom : D+(g.natDegree+u.natDegree+1)≤cap)
    (apart : tmp<D ∨ D+(g.natDegree+u.natDegree+1)≤tmp) (scratch : tmp<cap)
    (ag : ∀ j≤g.natDegree, s.fields (A+j)=g.coeff (g.natDegree-j) ∧ A+j<cap ∧
      (A+j<D ∨ D+(g.natDegree+u.natDegree+1)≤A+j) ∧ A+j≠tmp)
    (bu : ∀ k≤2*g.natDegree+u.natDegree, s.fields (B+k)=
        (if g.natDegree≤k then u.coeff (k-g.natDegree) else 0) ∧ B+k<cap ∧
      (B+k<D ∨ D+(g.natDegree+u.natDegree+1)≤B+k) ∧ B+k≠tmp) :
    let R := g.natDegree+u.natDegree+1
    let y := (step P)^[(7*(g.natDegree+1)+10)*R+1] s
    y.pc=ret ∧ y.status=.running ∧ (∀ i<R, y.fields (D+i)=(g*u).coeff i) ∧
    (∀ k, (k<D ∨ D+R≤k) → k≠tmp → y.fields k=s.fields k) ∧
    y.fieldOps=s.fieldOps+2*(g.natDegree+1)*R ∧ y.fieldSpace≤cap := by
  obtain ⟨pc',live',cells,frame,charge,space⟩ := rows_run P entry ret s loc regs pc live ix room outroom
    scratch apart (fun j hj ↦ by simpa using (ag j (by omega)).2) (fun i hi j hj ↦ by
      simpa [Nat.add_assoc] using (bu (i+j) (by omega)).2)
  refine ⟨pc',live',?_,frame,charge,space⟩
  intro i hi
  rw [cells i hi,← product_window]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have lj := Finset.mem_range.mp hj
  simp only [Nat.mul_one,Nat.add_assoc,(ag j (by omega)).1,(bu (i+j) (by omega)).1]

end ANTLocal.Ch18.MPScalar
