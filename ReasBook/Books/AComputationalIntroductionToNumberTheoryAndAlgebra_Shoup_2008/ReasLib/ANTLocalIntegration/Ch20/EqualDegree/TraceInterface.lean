/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Field.Defs

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation.FieldRAM Polynomial

/-- Registers for the reusable trace pass. The input polynomial occupies
zero through d, the sample starts at d+1, and the trace starts at 3*d+1. -/
structure TracePorts {F : Type*} (s : State F) (d : ℕ) : Prop where
  width : s.naturals 120=d
  sample : s.naturals 121=d+1
  square : s.naturals 122=4*d+1
  trace : s.naturals 123=3*d+1
  one : s.naturals 124=1
  temp : s.naturals 129=6*d+1
  zero : s.naturals 130=0

theorem TracePorts.congr {F : Type*} {s z : State F} {d : ℕ} (old : TracePorts s d)
    (frame : ∀ r, r∈[120,121,122,123,124,129,130] → z.naturals r=s.naturals r) :
    TracePorts z d := by
  constructor
  · simpa [frame 120 (by decide)] using old.width
  · simpa [frame 121 (by decide)] using old.sample
  · simpa [frame 122 (by decide)] using old.square
  · simpa [frame 123 (by decide)] using old.trace
  · simpa [frame 124 (by decide)] using old.one
  · simpa [frame 129 (by decide)] using old.temp
  · simpa [frame 130 (by decide)] using old.zero

structure TraceMemory {F : Type*} [Field F] (s : State F) (d : ℕ) (f a z : F[X]) : Prop where
  modulus : ∀ i < d+1, s.fields i=f.coeff i
  sample : ∀ i < d, s.fields (d+1+i)=a.coeff i
  trace : ∀ i < d, s.fields (3*d+1+i)=z.coeff i
  workZero : ∀ i < 2*d, s.fields (4*d+1+i)=0

end ANTLocal.Ch20.EDFMachine
end
