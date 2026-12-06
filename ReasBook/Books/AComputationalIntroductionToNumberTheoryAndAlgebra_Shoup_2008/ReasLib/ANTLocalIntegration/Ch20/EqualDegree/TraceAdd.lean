/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation.FieldRAM

/-- One coefficient pass computes the next binary-trace accumulator from a
modular square and the original sample. The square's low cells are cleared
for the next use of the multiplication scratch bank. -/
def traceAddCode (entry : ℕ) : Program :=
  [.branchNatEq 125 120 (entry+8) (entry+1),
   .natAdd 126 121 125, .natAdd 127 122 125, .natAdd 128 123 125,
   .fieldAdd 128 126 127, .fieldConst 127 0,
   .natAdd 125 125 124, .jump entry]

structure TraceAddEntry {F : Type*} (s : State F) (entry d A C H i : ℕ) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  width : s.naturals 120=d
  sampleBase : s.naturals 121=A
  squareBase : s.naturals 122=C
  traceBase : s.naturals 123=H
  one : s.naturals 124=1
  index : s.naturals 125=i

structure TraceAddRow {F : Type*} [Ring F] (s z : State F) (entry d A C H i : ℕ) : Prop where
  ready : TraceAddEntry z entry d A C H (i+1)
  charge : z.fieldOps=s.fieldOps+1
  space : z.fieldSpace≤max s.fieldSpace (max (A+d) (max (C+d) (H+d)))
  naturals : ∀ r, r<125 ∨ 128<r → z.naturals r=s.naturals r
  trace : z.fields (H+i)=s.fields (A+i)+s.fields (C+i)
  scratch : z.fields (C+i)=0
  frame : ∀ x, x≠H+i → x≠C+i → z.fields x=s.fields x

set_option maxHeartbeats 1500000 in
private theorem traceAdd_row {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t entry d A C H i : ℕ)
    (fetch : ∀ j<8, code[entry+j]?=(traceAddCode entry)[j]?)
    (ready : TraceAddEntry (run code input t) entry d A C H i)
    (hi : i<d) (different : H+i≠C+i) :
    TraceAddRow (run code input t) (run code input (t+8)) entry d A C H i := by
  have e0 : code[entry]?=some (.branchNatEq 125 120 (entry+8) (entry+1)) := by
    simpa [traceAddCode] using fetch 0 (by decide)
  have e1 : code[entry+1]?=some (.natAdd 126 121 125) := fetch 1 (by decide)
  have e2 : code[entry+2]?=some (.natAdd 127 122 125) := fetch 2 (by decide)
  have e3 : code[entry+3]?=some (.natAdd 128 123 125) := fetch 3 (by decide)
  have e4 : code[entry+4]?=some (.fieldAdd 128 126 127) := fetch 4 (by decide)
  have e5 : code[entry+5]?=some (.fieldConst 127 0) := fetch 5 (by decide)
  have e6 : code[entry+6]?=some (.natAdd 125 125 124) := fetch 6 (by decide)
  have e7 : code[entry+7]?=some (.jump entry) := fetch 7 (by decide)
  have stepping : run code input (t+8) =
      { run code input t with
        pc := entry
        naturals := Function.update (Function.update (Function.update (Function.update
          (run code input t).naturals 126 (A+i)) 127 (C+i)) 128 (H+i)) 125 (i+1)
        fields := Function.update (Function.update (run code input t).fields (H+i)
          ((run code input t).fields (A+i)+(run code input t).fields (C+i))) (C+i) 0
        fieldOps := (run code input t).fieldOps+1
        fieldSpace := max (max (max (max (run code input t).fieldSpace (H+i+1))
          (A+i+1)) (C+i+1)) (C+i+1) } := by
    simp only [run]
    simp [step,ready.pc,ready.live,ready.width,ready.sampleBase,ready.squareBase,ready.traceBase,
      ready.one,ready.index,e0,e1,e2,e3,e4,e5,e6,e7,nextNat,nextField,touch,Nat.add_assoc,
      Ne.symm (Nat.ne_of_lt hi), Nat.ne_of_lt hi]
  rw [stepping]
  dsimp only
  have h126 : ∀ r, r<125 ∨ 128<r → r≠126 := by omega
  have h127 : ∀ r, r<125 ∨ 128<r → r≠127 := by omega
  have h128 : ∀ r, r<125 ∨ 128<r → r≠128 := by omega
  have h125 : ∀ r, r<125 ∨ 128<r → r≠125 := by omega
  refine ⟨⟨rfl,ready.live,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  · simpa using ready.width
  · simpa using ready.sampleBase
  · simpa using ready.squareBase
  · simpa using ready.traceBase
  · simpa using ready.one
  · simp
  · simp only [max_le_iff]
    omega
  · intro r hr
    simp [Function.update_of_ne, h126 r hr, h127 r hr, h128 r hr, h125 r hr]
  · simp [Function.update_of_ne different]
  · simp
  · intro x hx hy
    simp [Function.update_of_ne hx, Function.update_of_ne hy]

structure TraceAddResult {F : Type*} [Ring F] (s z : State F) (ret d A C H : ℕ) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  charge : z.fieldOps=s.fieldOps+d
  space : z.fieldSpace≤max s.fieldSpace (max (A+d) (max (C+d) (H+d)))
  naturals : ∀ r, r<125 ∨ 128<r → z.naturals r=s.naturals r
  trace : ∀ i<d, z.fields (H+i)=s.fields (A+i)+s.fields (C+i)
  scratch : ∀ i<d, z.fields (C+i)=0
  frame : ∀ x, (x<H ∨ H+d≤x) → (x<C ∨ C+d≤x) → z.fields x=s.fields x

/-- The code depends only on register values and arbitrary source coefficients.
All fields outside the trace and low square intervals are preserved. -/
theorem traceAdd_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t entry d A C H : ℕ)
    (fetch : ∀ j<8, code[entry+j]?=(traceAddCode entry)[j]?)
    (ready : TraceAddEntry (run code input t) entry d A C H 0)
    (sampleTrace : A+d≤H ∨ H+d≤A)
    (sampleSquare : A+d≤C ∨ C+d≤A)
    (traceSquare : H+d≤C ∨ C+d≤H) :
    TraceAddResult (run code input t) (run code input (t+(8*d+1))) (entry+8) d A C H := by
  let seed := run code input t
  let work := max (A+d) (max (C+d) (H+d))
  have inv : ∀ i≤d,
      let z := run code input (t+8*i)
      TraceAddEntry z entry d A C H i ∧
      z.fieldOps=seed.fieldOps+i ∧ z.fieldSpace≤max seed.fieldSpace work ∧
      (∀ r, r<125 ∨ 128<r → z.naturals r=seed.naturals r) ∧
      (∀ j<i, z.fields (H+j)=seed.fields (A+j)+seed.fields (C+j)) ∧
      (∀ j<i, z.fields (C+j)=0) ∧
      ∀ x, (x<H ∨ H+i≤x) → (x<C ∨ C+i≤x) → z.fields x=seed.fields x := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa [seed] using And.intro ready (show seed.fieldOps=seed.fieldOps+0 ∧
        seed.fieldSpace≤max seed.fieldSpace work ∧
        (∀ r, r<125 ∨ 128<r → seed.naturals r=seed.naturals r) ∧
        (∀ j<0, seed.fields (H+j)=seed.fields (A+j)+seed.fields (C+j)) ∧
        (∀ j<0, seed.fields (C+j)=0) ∧
        ∀ x, (x<H ∨ H+0≤x) → (x<C ∨ C+0≤x) → seed.fields x=seed.fields x from
        ⟨by simp,le_max_left _ _,fun _ _ ↦ rfl,by simp,by simp,fun _ _ _ ↦ rfl⟩)
    | succ i ih =>
      intro hi
      obtain ⟨start,charge,sp,controls,sums,zeros,frame⟩ := ih (by omega)
      have staged : t+8*(i+1)=(t+8*i)+8 := by omega
      dsimp only
      rw [staged]
      have row := traceAdd_row code input (t+8*i) entry d A C H i fetch start (by omega) (by omega)
      refine ⟨row.ready,by rw [row.charge,charge,Nat.add_assoc],?_,?_,?_,?_,?_⟩
      · exact row.space.trans (max_le sp (le_max_right _ _))
      · intro r hr
        exact (row.naturals r hr).trans (controls r hr)
      · intro j hj
        by_cases eq : j=i
        · subst j
          rw [row.trace,frame (A+i) (by omega) (by omega),frame (C+i) (by omega) (by omega)]
        · rw [row.frame _ (by omega) (by omega),sums _ (by omega)]
      · intro j hj
        by_cases eq : j=i
        · subst j
          exact row.scratch
        · rw [row.frame _ (by omega) (by omega),zeros _ (by omega)]
      · intro x hx hy
        rw [row.frame _ (by omega) (by omega),frame _ (by omega) (by omega)]
  obtain ⟨start,charge,sp,controls,sums,zeros,frame⟩ := inv d (le_refl d)
  have e0 : code[entry]?=some (.branchNatEq 125 120 (entry+8) (entry+1)) := by
    simpa [traceAddCode] using fetch 0 (by decide)
  have exit : run code input (t+(8*d+1)) = {run code input (t+8*d) with pc := entry+8} := by
    rw [←Nat.add_assoc]
    simp [run,step,start.pc,start.live,e0,start.index,start.width]
  rw [exit]
  exact ⟨rfl,start.live,charge,sp,controls,sums,zeros,frame⟩

end ANTLocal.Ch20.EDFMachine
end
