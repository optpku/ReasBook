/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

namespace ANTLocal.Ch17.UnitDivisionMachine

open ANTLocal.Computation.FieldRAM
open Polynomial

/-- Find the canonical width of a dense remainder bank. Register 49 supplies
its base address and register 42 supplies its initial and final width. -/
def scanRemainderCode (entry : ℕ) : Program :=
  [.natConst 40 1, .natConst 43 0,
   .branchNatEq 42 43 (entry+8) (entry+3),
   .natSub 44 42 40, .natAdd 44 49 44,
   .branchFieldZero 44 (entry+6) (entry+9),
   .natSub 42 42 40, .jump (entry+2), .natConst 42 1]

private def scanFrame {F : Type*} (s z : State F) : Prop :=
  ∀ i, i≠40 → i≠42 → i≠43 → i≠44 → z.naturals i=s.naturals i

private theorem scan_frame_trans {F : Type*} {s t z : State F}
    (h : scanFrame s t) (j : scanFrame t z) : scanFrame s z :=
  fun i a b c d => (j i a b c d).trans (h i a b c d)

private theorem scan_run_add {F : Type*} [Ring F] (code : Program) (input : Input F) (a b : ℕ) :
    run code input (a+b) = (step code)^[b] (run code input a) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [Nat.add_succ]
      simp only [run]
      rw [ih, Function.iterate_succ_apply']

private structure ScanAt {F : Type*} (s : State F) (entry base k : ℕ) : Prop where
  pc : s.pc=entry+2
  live : s.status=.running
  baseReg : s.naturals 49=base
  widthReg : s.naturals 42=k
  unit : s.naturals 40=1
  zero : s.naturals 43=0

variable {F : Type*} [Ring F] {code : Program} {input : Input F} {entry : ℕ}

private theorem scan_prepare
    (fetch : ∀ j < 9, code[entry+j]?=(scanRemainderCode entry)[j]?)
    (s : State F) (base k : ℕ)
    (pc : s.pc=entry) (live : s.status=.running)
    (b : s.naturals 49=base) (w : s.naturals 42=k) :
    let z := (step code)^[2] s
    ScanAt z entry base k ∧ scanFrame s z ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have f0 : code[entry]?=some (.natConst 40 1) := by
    simpa [scanRemainderCode] using fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.natConst 43 0) := fetch 1 (by decide)
  dsimp only
  simp [step, Function.iterate_succ_apply', pc, live, f0, f1, nextNat, Nat.add_assoc, scanFrame]
  refine ⟨⟨rfl,rfl,?_,?_,by simp,by simp⟩,?_⟩
  · simpa using b
  · simpa using w
  intro i a _ c _
  rw [Function.update_of_ne c, Function.update_of_ne a]

private theorem scan_descend
    (fetch : ∀ j < 9, code[entry+j]?=(scanRemainderCode entry)[j]?)
    (s : State F) (base k width room : ℕ) (ready : ScanAt s entry base k)
    (fit : width≤k) (space : s.fieldSpace≤room) (bank : base+k≤room)
    (belowTop : ∀ i, width≤i → i<k → s.fields (base+i)=0)
    (top : 0<width → s.fields (base+(width-1))≠0) :
    let z := (step code)^[6*(k-width)+(if width=0 then 2 else 4)] s
    z.pc=entry+9 ∧ z.status=.running ∧ z.naturals 42=max width 1 ∧
      scanFrame s z ∧ z.fields=s.fields ∧ z.fieldSpace≤room ∧
      z.fieldOps = s.fieldOps+(k-width)+(if width=0 then 0 else 1) := by
  classical
  have f2 : code[entry+2]?=some (.branchNatEq 42 43 (entry+8) (entry+3)) := fetch 2 (by decide)
  have f3 : code[entry+3]?=some (.natSub 44 42 40) := fetch 3 (by decide)
  have f4 : code[entry+4]?=some (.natAdd 44 49 44) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.branchFieldZero 44 (entry+6) (entry+9)) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.natSub 42 42 40) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.jump (entry+2)) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.natConst 42 1) := fetch 8 (by decide)
  induction k generalizing s with
  | zero =>
      have hz : width=0 := by omega
      subst width
      obtain ⟨p,l,_,w,_,z⟩ := ready
      simp [step, Function.iterate_succ_apply', nextNat, p, l, w, z, f2, f8,
        Nat.add_assoc, space, scanFrame]
      intro i _ h _ _
      rw [Function.update_of_ne h]
  | succ k ih =>
      obtain ⟨p,l,b,w,u,z⟩ := ready
      by_cases eq : width=k+1
      · subst width
        have last : s.fields (base+k)≠0 := by simpa using top (by omega)
        simp [step, Function.iterate_succ_apply', nextNat, touch, p,l,b,w,u,z,last,
          f2,f3,f4,f5, Nat.add_assoc, scanFrame]
        refine ⟨?_, space, bank⟩
        intro i _ _ _ h
        rw [Function.update_of_ne h]
      · have smaller : width≤k := by omega
        have last : s.fields (base+k)=0 := belowTop k smaller (by omega)
        let t := (step code)^[6] s
        have ht : ScanAt t entry base k ∧ t.fields=s.fields ∧
            t.fieldSpace=max s.fieldSpace (base+k+1) ∧ t.fieldOps=s.fieldOps+1 ∧
            scanFrame s t := by
          simp [t, step, Function.iterate_succ_apply', nextNat, touch, p,l,b,w,u,z,last,
            f2,f3,f4,f5,f6,f7, Nat.add_assoc, scanFrame]
          refine ⟨⟨rfl,rfl,?_,by simp,?_,?_⟩,?_⟩
          · simpa using b
          · simpa using u
          · simpa using z
          · intro i _ h _ j
            rw [Function.update_of_ne h, Function.update_of_ne j]
        obtain ⟨tready, tfields, tspace, tops, tframe⟩ := ht
        have hroom : t.fieldSpace≤room := by rw [tspace]; exact max_le space (by omega)
        have next := ih t tready smaller hroom (by omega)
          (fun i hi hki => by rw [tfields]; exact belowTop i hi (by omega))
          (fun hp => by rw [tfields]; exact top hp)
        have clock : 6*(k+1-width)+(if width=0 then 2 else 4)
            = (6*(k-width)+(if width=0 then 2 else 4))+6 := by omega
        dsimp only at next ⊢
        rw [clock, Function.iterate_add_apply]
        obtain ⟨q, live, reg, fr, fields, sp, ops⟩ := next
        refine ⟨q, live, reg, scan_frame_trans tframe fr, fields.trans tfields, sp, ?_⟩
        rw [ops, tops]
        omega

/-- The executable descending scanner leaves the bank intact, uses at most
one charged zero test per declared cell, and returns length one for zero. -/
theorem scanRemainder_correct
    (fetch : ∀ j < 9, code[entry+j]?=(scanRemainderCode entry)[j]?)
    (time base k : ℕ) (p : F[X])
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (baseReg : (run code input time).naturals 49=base)
    (widthReg : (run code input time).naturals 42=k)
    (degree : p.degree < (k : WithBot ℕ))
    (coeffs : ∀ i<k, (run code input time).fields (base+i)=p.coeff i) :
    ∃ fuel : ℕ, let s := run code input time
    let z := run code input (time+fuel)
    z.pc=entry+9 ∧ z.status=.running ∧ z.naturals 42=p.natDegree+1 ∧
      (∀ i, i≠40 → i≠42 → i≠43 → i≠44 → z.naturals i=s.naturals i) ∧
      z.fields=s.fields ∧ z.fieldOps≤s.fieldOps+k ∧ z.fieldSpace≤max s.fieldSpace (base+k) := by
  classical
  let s := run code input time
  let t := (step code)^[2] s
  let width := if p=0 then 0 else p.natDegree+1
  let room := max s.fieldSpace (base+k)
  obtain ⟨tready, tframe, tfields, tops, tspace⟩ := scan_prepare fetch s base k pc live baseReg widthReg
  have wle : width≤k := by
    by_cases hp : p=0
    · simp [width, hp]
    · rw [degree_eq_natDegree hp] at degree
      simp only [Nat.cast_lt] at degree
      simp [width, hp, degree]
  have nw : max width 1 = p.natDegree+1 := by
    by_cases hp : p=0
    · simp [width, hp]
    · rw [show width=p.natDegree+1 by simp [width,hp], max_eq_left (by omega)]
  have above : ∀ i, width≤i → i<k → t.fields (base+i)=0 := by
    intro i hi hik
    rw [tfields, coeffs i hik]
    by_cases hp : p=0
    · simp [hp]
    · apply coeff_eq_zero_of_natDegree_lt
      simpa [width, hp, Nat.succ_le_iff] using hi
  have last : 0<width → t.fields (base+(width-1))≠0 := by
    intro h
    have hp : p≠0 := by
      intro eq
      simp [width, eq] at h
    have heq : width-1=p.natDegree := by simp [width, hp]
    rw [heq, tfields, coeffs _ (by
      have : width=p.natDegree+1 := by simp [width,hp]
      omega)]
    exact fun zero => hp (leadingCoeff_eq_zero.mp zero)
  have troom : t.fieldSpace≤room := tspace ▸ le_max_left _ _
  let count := 6*(k-width)+(if width=0 then 2 else 4)
  let z := (step code)^[count] t
  obtain ⟨zpc, zlive, zn, zframe, zfields, zspace, zops⟩ :=
    scan_descend fetch t base k width room tready wle troom (le_max_right _ _) above last
  have trace : run code input (time+(2+count))=z := by
    rw [scan_run_add, Nat.add_comm 2 count, Function.iterate_add_apply]
  refine ⟨2+count, ?_⟩
  rw [trace]
  refine ⟨zpc, zlive, zn.trans nw, scan_frame_trans tframe zframe, zfields.trans tfields, ?_, zspace⟩
  change z.fieldOps ≤ s.fieldOps+k
  rw [zops, tops]
  split <;> omega

end ANTLocal.Ch17.UnitDivisionMachine
