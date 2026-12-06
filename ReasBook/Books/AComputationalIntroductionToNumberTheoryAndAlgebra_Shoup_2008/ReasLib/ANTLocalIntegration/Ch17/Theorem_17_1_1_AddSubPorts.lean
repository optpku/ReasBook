/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM

@[expose] public section

open ANTLocal.Computation
open ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17

/-- The two coefficientwise arithmetic operations share exactly the same bank
step; only the field instruction and value differ. -/
inductive AddSub where
  | add
  | sub
  deriving DecidableEq

def AddSub.value {F : Type*} [Ring F] (op : AddSub) (x y : F) : F :=
  match op with
  | .add => x + y
  | .sub => x - y

/-- Absolute-entry tape. Natural registers `d`, `a`, and `b` contain the
indirect output and input addresses. -/
def AddSub.tape (op : AddSub) (d a b : ℕ) : Program :=
  [match op with
   | .add => .fieldAdd d a b
   | .sub => .fieldSub d a b]

@[simp] theorem AddSub.tape_length (op : AddSub) (d a b : ℕ) :
    (op.tape d a b).length = 1 := rfl

/-- The two source ports, in their actual `nextField` order. -/
def AddSub.readPorts {F : Type*} (s : State F) (a b : ℕ) : List ℕ :=
  [s.naturals a, s.naturals b]

/-- One actual machine step of the common add/subtraction bank loop. The
hypotheses allow an arbitrary running state positioned at absolute entry zero. -/
theorem AddSub.step_bank {F : Type*} [Ring F]
    (op : AddSub) (d a b : ℕ) (s : State F)
    (hpc : s.pc = 0) (hrunning : s.status = .running) :
    step (op.tape d a b) s =
      nextField s (s.naturals d)
        (op.value (s.fields (s.naturals a)) (s.fields (s.naturals b)))
        (AddSub.readPorts s a b) 1 := by
  cases op <;>
    simp [step, AddSub.tape, AddSub.value, AddSub.readPorts, hpc, hrunning]

@[simp] theorem AddSub.step_pc {F : Type*} [Ring F]
    (op : AddSub) (d a b : ℕ) (s : State F)
    (hpc : s.pc = 0) (hrunning : s.status = .running) :
    (step (op.tape d a b) s).pc = s.pc + 1 := by
  rw [step_bank op d a b s hpc hrunning]
  rfl

@[simp] theorem AddSub.step_fieldOps {F : Type*} [Ring F]
    (op : AddSub) (d a b : ℕ) (s : State F)
    (hpc : s.pc = 0) (hrunning : s.status = .running) :
    (step (op.tape d a b) s).fieldOps = s.fieldOps + 1 := by
  rw [step_bank op d a b s hpc hrunning]
  rfl

@[simp] theorem AddSub.step_output {F : Type*} [Ring F]
    (op : AddSub) (d a b : ℕ) (s : State F)
    (hpc : s.pc = 0) (hrunning : s.status = .running) :
    (step (op.tape d a b) s).fields (s.naturals d) =
      op.value (s.fields (s.naturals a)) (s.fields (s.naturals b)) := by
  rw [step_bank op d a b s hpc hrunning]
  simp [nextField, touch]

theorem AddSub.step_other_fields {F : Type*} [Ring F]
    (op : AddSub) (d a b : ℕ) (s : State F)
    (hpc : s.pc = 0) (hrunning : s.status = .running)
    (i : ℕ) (hi : i ≠ s.naturals d) :
    (step (op.tape d a b) s).fields i = s.fields i := by
  rw [step_bank op d a b s hpc hrunning]
  simp [nextField, touch, hi]

@[simp] theorem AddSub.step_naturals {F : Type*} [Ring F]
    (op : AddSub) (d a b : ℕ) (s : State F)
    (hpc : s.pc = 0) (hrunning : s.status = .running) :
    (step (op.tape d a b) s).naturals = s.naturals := by
  rw [step_bank op d a b s hpc hrunning]
  rfl

@[simp] theorem AddSub.step_status {F : Type*} [Ring F]
    (op : AddSub) (d a b : ℕ) (s : State F)
    (hpc : s.pc = 0) (hrunning : s.status = .running) :
    (step (op.tape d a b) s).status = s.status := by
  rw [step_bank op d a b s hpc hrunning]
  rfl

/-- Exact port/space accounting, including the write port. -/
@[simp] theorem AddSub.step_fieldSpace {F : Type*} [Ring F]
    (op : AddSub) (d a b : ℕ) (s : State F)
    (hpc : s.pc = 0) (hrunning : s.status = .running) :
    (step (op.tape d a b) s).fieldSpace =
      max (max s.fieldSpace (s.naturals d + 1))
        (max (s.naturals a + 1) (s.naturals b + 1)) := by
  rw [step_bank op d a b s hpc hrunning]
  simp [nextField, touch, AddSub.readPorts, max_assoc]

end ANTLocal.Ch17
