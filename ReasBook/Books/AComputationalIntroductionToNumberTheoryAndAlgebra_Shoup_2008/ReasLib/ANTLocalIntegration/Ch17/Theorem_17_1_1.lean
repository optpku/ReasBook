/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Algorithm_17_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_DenseAddSub
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.FieldDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
import Mathlib.Tactic.IntervalCases
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17
open ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

/-- The source's dense schoolbook product, with the coefficient arrays read
from the public input layout and the result copied into the output bank. -/
def polynomialMulTape : Program :=
  [.natAdd 8 0 60, .natAdd 0 1 60, .natConst 4 0, .natConst 9 0,
   .natAdd 10 8 60, .natAdd 11 8 0, .natAdd 5 11 11] ++ schoolbookMulCode 7 ++
  [.natConst 50 0, .natAdd 49 11 50, .natAdd 51 8 0] ++ copyBankCode 28 ++
  [.natAdd 1 8 0, .natConst 0 0, .halt]

attribute [local irreducible] run

private theorem mul_start {R : Type*} [Ring R] (g h : R[X]) :
    let m := g.natDegree+1
    let n := h.natDegree+1
    let input := polynomialInput [] [g,h]
    let s := run polynomialMulTape input 7
    s.pc=7 ∧ s.status=.running ∧ s.naturals 8=m ∧ s.naturals 0=n ∧
      s.naturals 4=0 ∧ s.naturals 9=0 ∧ s.naturals 10=m ∧
      s.naturals 11=m+n ∧ s.naturals 5=(m+n)+(m+n) ∧
      s.fields=(initial input).fields ∧ s.fieldOps=0 ∧ s.fieldSpace=m+n := by
  dsimp only
  let input := polynomialInput [] [g,h]
  let m := g.natDegree+1
  let n := h.natDegree+1
  let s0 := initial input
  have st0 : run polynomialMulTape input 0 = s0 := by simp only [run, s0]
  let s1 := nextNat s0 8 m
  have i0 : polynomialMulTape[0]? = some (.natAdd 8 0 60) := rfl
  have st1 : run polynomialMulTape input 1 = s1 := by
    rw [run, st0]
    simp [step, i0, nextNat, s0, s1, initial, input, polynomialInput, m, n]
  let s2 := nextNat s1 0 n
  have i1 : polynomialMulTape[1]? = some (.natAdd 0 1 60) := rfl
  have st2 : run polynomialMulTape input 2 = s2 := by
    rw [run, st1]
    simp [step, i1, nextNat, s0, s1, s2, initial, input, polynomialInput, m, n]
  let s3 := nextNat s2 4 0
  have i2 : polynomialMulTape[2]? = some (.natConst 4 0) := rfl
  have st3 : run polynomialMulTape input 3 = s3 := by
    rw [run, st2]
    simp [step, i2, nextNat, s0, s1, s2, s3, initial, input, polynomialInput, m, n]
  let s4 := nextNat s3 9 0
  have i3 : polynomialMulTape[3]? = some (.natConst 9 0) := rfl
  have st4 : run polynomialMulTape input 4 = s4 := by
    rw [run, st3]
    simp [step, i3, nextNat, s0, s1, s2, s3, s4, initial, input, polynomialInput, m, n]
  let s5 := nextNat s4 10 m
  have i4 : polynomialMulTape[4]? = some (.natAdd 10 8 60) := rfl
  have st5 : run polynomialMulTape input 5 = s5 := by
    rw [run, st4]
    simp [step, i4, nextNat, s0, s1, s2, s3, s4, s5, initial, input, polynomialInput, m, n]
  let s6 := nextNat s5 11 (m+n)
  have i5 : polynomialMulTape[5]? = some (.natAdd 11 8 0) := rfl
  have st6 : run polynomialMulTape input 6 = s6 := by
    rw [run, st5]
    simp [step, i5, nextNat, s0, s1, s2, s3, s4, s5, s6, initial, input, polynomialInput, m, n]
  let s7 := nextNat s6 5 ((m+n)+(m+n))
  have i6 : polynomialMulTape[6]? = some (.natAdd 5 11 11) := rfl
  have st7 : run polynomialMulTape input 7 = s7 := by
    rw [run, st6]
    simp [step, i6, nextNat, s0, s1, s2, s3, s4, s5, s6, s7, initial, input, polynomialInput, m, n]
  change (run polynomialMulTape input 7).pc = _ ∧ _
  rw [st7]
  simp only [s0, s1, s2, s3, s4, s5, s6, s7, nextNat, initial, input, polynomialInput]
  simp [m,n,polynomialCoefficients] <;> omega

private theorem mul_block_get (k : ℕ) (hk : k < 18) :
    polynomialMulTape[7+k]? = (schoolbookMulCode 7)[k]? := by
  interval_cases k <;> rfl

private theorem copy_block_get (k : ℕ) (hk : k < 8) :
    polynomialMulTape[28+k]? = (copyBankCode 28)[k]? := by
  interval_cases k <;> rfl

private theorem mul_copy_setup {R : Type*} [Ring R] (input : Input R) (time m n : ℕ)
    (pc : (run polynomialMulTape input time).pc=25)
    (live : (run polynomialMulTape input time).status=.running)
    (rm : (run polynomialMulTape input time).naturals 8=m)
    (rn : (run polynomialMulTape input time).naturals 0=n)
    (rw : (run polynomialMulTape input time).naturals 11=m+n) :
    let s := run polynomialMulTape input time
    let z := run polynomialMulTape input (time+3)
    z.pc=28 ∧ z.status=.running ∧ z.naturals 49=m+n ∧ z.naturals 50=0 ∧
      z.naturals 51=m+n ∧ z.naturals 8=m ∧ z.naturals 0=n ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have a : polynomialMulTape[25]? = some (.natConst 50 0) := rfl
  have b : polynomialMulTape[26]? = some (.natAdd 49 11 50) := rfl
  have c : polynomialMulTape[27]? = some (.natAdd 51 8 0) := rfl
  simp [run,step,pc,live,rm,rn,rw,nextNat,a,b,c]

private theorem mul_finish {R : Type*} [Ring R] (input : Input R) (time m n : ℕ)
    (pc : (run polynomialMulTape input time).pc=36)
    (live : (run polynomialMulTape input time).status=.running)
    (rm : (run polynomialMulTape input time).naturals 8=m)
    (rn : (run polynomialMulTape input time).naturals 0=n) :
    let s := run polynomialMulTape input time
    let z := run polynomialMulTape input (time+3)
    z.status=.done ∧ readOutput z=⟨[],List.ofFn (fun i : Fin (m+n) => s.fields i.val)⟩ ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=max s.fieldSpace (m+n) := by
  have a : polynomialMulTape[36]? = some (.natAdd 1 8 0) := rfl
  have b : polynomialMulTape[37]? = some (.natConst 0 0) := rfl
  have c : polynomialMulTape[38]? = some .halt := rfl
  simp [run,step,pc,live,rm,rn,nextNat,a,b,c,readOutput]

private theorem decode_padded {R : Type*} [Ring R] (p : R[X]) (k : ℕ)
    (hk : p.natDegree < k) :
    polynomialOfList (List.ofFn (fun i : Fin k => p.coeff i.val)) = p := by
  ext j
  rw [polynomialOfList, finsetSum_coeff]
  simp only [List.length_ofFn, coeff_monomial]
  by_cases hj : j < k
  · rw [Finset.sum_eq_single j]
    · simp [List.getElem?_ofFn, hj]
    · intro i _ hi
      simp [hi,ne_comm]
    · simp [hj]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
    intro i hi
    have hji : i ≠ j := by
      have hlt := Finset.mem_range.mp hi
      omega
    simp [hji,ne_comm]


set_option maxHeartbeats 1300000 in
/-- A single finite FieldRAM tape computes the dense product with two
charged ring operations per pair and linear auxiliary storage. -/
theorem polynomial_multiplication_has_source_workspace {R : Type*} [CommRing R] (g h : R[X]) :
    ∃ out : Output R, polynomialOutput out (g*h) ∧
      ComputesWithWorkspace polynomialMulTape (polynomialInput [] [g,h]) out
        (2*(g.natDegree+1)*(h.natDegree+1)) (3*(g.natDegree+h.natDegree+2)) := by
  let m := g.natDegree+1
  let n := h.natDegree+1
  let w := m+n
  let input := polynomialInput [] [g,h]
  let s := run polynomialMulTape input 7
  have fdata : input.fields = polynomialCoefficients g ++ polynomialCoefficients h := by
    simp [input,polynomialInput]
  have len : input.fields.length = w := by
    rw [fdata]
    simp [w,m,n,polynomialCoefficients] <;> omega
  obtain ⟨pc,live,s8,s0,s4,s9,s10,s11,s5,fs,ops,space⟩ := mul_start g h
  have read_g (i : ℕ) (hi : i<m) : s.fields (0+i) = g.coeff i := by
    rw [fs,zero_add]
    change (input.fields[i]?).getD 0 = _
    rw [fdata, List.getElem?_append_left (by simpa [m,polynomialCoefficients] using hi)]
    simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos (show i<g.natDegree+1 from hi),Option.getD_some]
  have read_h (i : ℕ) (hi : i<n) : s.fields (m+i) = h.coeff i := by
    rw [fs]
    change (input.fields[m+i]?).getD 0 = _
    rw [fdata, List.getElem?_append_right (by simp [m,polynomialCoefficients])]
    have hI : m+i-(polynomialCoefficients g).length = i := by
      simp [m, polynomialCoefficients]
    rw [hI]
    simp only [polynomialCoefficients,List.getElem?_ofFn,dif_pos (show i<h.natDegree+1 from hi),Option.getD_some]
  have read_zero (i : ℕ) (_ : i<w) : s.fields (w+i) = 0 := by
    rw [fs]
    change (input.fields[w+i]?).getD 0 = _
    rw [List.getElem?_eq_none (by omega)]
    rfl
  let t := 7+m*(12+7*n)+1
  obtain ⟨pc', live', ops', space', _, product⟩ :=
    schoolbookMul_polynomial_correct polynomialMulTape input 7 7 m n 0 m w (w+w) g h
      mul_block_get pc live s8 s0 s4 s9 s10 s11 s5 (by dsimp [w]; omega) (by rfl) (by dsimp [w]; omega)
      (by simp [m]) (by simp [n]) read_g read_h read_zero
  have regs := (schoolbookMul_correct polynomialMulTape input 7 7 m n 0 m w (w+w)
      mul_block_get pc live s8 s0 s4 s9 s10 s11 s5 (by dsimp [w]; omega) (by rfl)
      (by dsimp [w]; omega)).2.2.2.2.2.2
  obtain ⟨z8,z0,_,_,_,z11,_⟩ := regs
  obtain ⟨copyPC,copyLive,r49,r50,r51,r8,r0,keep,copyOps,copySpace⟩ :=
    mul_copy_setup input t m n pc' live' z8 z0 z11
  obtain ⟨outPC,outLive,outOps,outSpace,nats,copied,_⟩ :=
    copyBank_correct copy_block_get (t+3) w 0 w (Or.inr (by omega))
      copyPC copyLive r49 r50 r51
  let u := t+3+2+6*w+1
  let a := run polynomialMulTape input u
  have a8 : a.naturals 8=m := (nats 8 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans r8
  have a0 : a.naturals 0=n := (nats 0 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans r0
  obtain ⟨done,read,spent,room⟩ := mul_finish input u m n outPC outLive a8 a0
  let out : Output R := ⟨[], List.ofFn (fun i : Fin w => a.fields i.val)⟩
  refine ⟨out, ⟨rfl,?_⟩, ?_⟩
  · have coeffs : (fun i : Fin w => a.fields i.val) = fun i => (g*h).coeff i.val := by
      funext i
      have readCell := copied _ i.isLt
      rw [zero_add] at readCell
      rw [readCell, keep]
      exact product _ i.isLt
    rw [show out.fields = List.ofFn (fun i : Fin w => (g*h).coeff i.val) by simp [out,coeffs]]
    exact decode_padded _ _ (by dsimp [w,m,n]; exact natDegree_mul_le.trans_lt (by omega))
  · refine ⟨u+3,(run polynomialMulTape input (u+3)).fieldOps,
      (run polynomialMulTape input (u+3)).fieldSpace,⟨done,read,rfl,rfl⟩,?_,?_⟩
    · rw [spent,outOps,copyOps,ops',ops,zero_add]
      dsimp only [m,n]
      exact le_of_eq (by ac_rfl)
    · rw [room]
      have h1 : (run polynomialMulTape input t).fieldSpace ≤ 2*w+1 := by
        rw [space] at space'
        exact space'.trans (max_le (by omega) (by omega))
      have h2 : (run polynomialMulTape input (t+3)).fieldSpace ≤ 2*w+1 :=
        copySpace.le.trans h1
      have h3 : a.fieldSpace ≤ 2*w+1 :=
        outSpace.trans (max_le h2 (max_le (by omega) (by omega)))
      apply (max_le h3 (by omega)).trans
      dsimp [w,m,n]
      omega

/-- Addition, subtraction and multiplication with one shared source bound. -/
theorem polynomial_add_sub_mul_has_source_workspace {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (addCode subCode mulCode : Program) (C : ℕ), 0 < C ∧
      ∀ g h : R[X],
        (∃ out : Output R, polynomialOutput out (g+h) ∧
          ComputesWithWorkspace addCode (polynomialInput [] [g,h]) out
            (C*(g.natDegree+h.natDegree+2)) (C*(g.natDegree+h.natDegree+2))) ∧
        (∃ out : Output R, polynomialOutput out (g-h) ∧
          ComputesWithWorkspace subCode (polynomialInput [] [g,h]) out
            (C*(g.natDegree+h.natDegree+2)) (C*(g.natDegree+h.natDegree+2))) ∧
        (∃ out : Output R, polynomialOutput out (g*h) ∧
          ComputesWithWorkspace mulCode (polynomialInput [] [g,h]) out
            (C*(g.natDegree+1)*(h.natDegree+1)) (C*(g.natDegree+h.natDegree+2))) := by
  obtain ⟨addCode, subCode, C, positive, compute⟩ :=
    polynomial_add_sub_has_source_workspace (R := R)
  refine ⟨addCode, subCode, polynomialMulTape, max C 3, by omega, ?_⟩
  intro g h
  obtain ⟨⟨a, ha, fa, oa, sa, ea, ba, wa⟩, ⟨b, hb, fb, ob, sb, eb, bb, wb⟩⟩ :=
    compute g h
  obtain ⟨c, hc, fc, oc, sc, ec, bc, wc⟩ := polynomial_multiplication_has_source_workspace g h
  have small : C ≤ max C 3 := le_max_left _ _
  have two : 2 ≤ max C 3 := (show 2 ≤ 3 by decide).trans (le_max_right _ _)
  have three : 3 ≤ max C 3 := le_max_right _ _
  exact ⟨⟨a, ha, fa, oa, sa, ea, ba.trans (Nat.mul_le_mul_right _ small),
      wa.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)⟩,
    ⟨b, hb, fb, ob, sb, eb, bb.trans (Nat.mul_le_mul_right _ small),
      wb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)⟩,
    ⟨c, hc, fc, oc, sc, ec, bc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ two)),
      wc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ three) _)⟩⟩

theorem polynomial_basic_arithmetic {R : Type*} [CommRing R] [Nontrivial R] :
    (∃ (addCode subCode mulCode : Program) (C : ℕ), 0 < C ∧
      ∀ g h : R[X],
        (∃ out : Output R, polynomialOutput out (g+h) ∧
          ComputesWithWorkspace addCode (polynomialInput [] [g,h]) out
            (C*(g.natDegree+h.natDegree+2)) (C*(g.natDegree+h.natDegree+2))) ∧
        (∃ out : Output R, polynomialOutput out (g-h) ∧
          ComputesWithWorkspace subCode (polynomialInput [] [g,h]) out
            (C*(g.natDegree+h.natDegree+2)) (C*(g.natDegree+h.natDegree+2))) ∧
        (∃ out : Output R, polynomialOutput out (g*h) ∧
          ComputesWithWorkspace mulCode (polynomialInput [] [g,h]) out
            (C*(g.natDegree+1)*(h.natDegree+1)) (C*(g.natDegree+h.natDegree+2)))) ∧
    (∃ (code : Program) (C : ℕ), 0 < C ∧
      ∀ g h : R[X], h ≠ 0 → IsUnit h.leadingCoeff →
        ∃ (out : Output R) (q r : R[X]),
          out.naturals = [q.natDegree+1,r.natDegree+1] ∧
          out.fields = polynomialCoefficients q ++ polynomialCoefficients r ∧
          g = h*q+r ∧ r.degree < h.degree ∧
          ComputesWithWorkspace code (polynomialInput [] [g,h]) out
            (C*(h.natDegree+1)*(q.natDegree+1))
            (C*(g.natDegree+h.natDegree+2))) := by
  exact ⟨polynomial_add_sub_mul_has_source_workspace, polynomial_division_algorithm⟩
end ANTLocal.Ch17
