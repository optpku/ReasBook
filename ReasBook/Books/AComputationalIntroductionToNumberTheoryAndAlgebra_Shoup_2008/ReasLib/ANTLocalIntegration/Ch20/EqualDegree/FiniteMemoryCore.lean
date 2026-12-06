/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- A live machine state has finite natural support and no field values
past its tracked field-space high-water mark. -/
structure FiniteMemory {F : Type*} [Zero F] (s : State F) : Prop where
  naturals : ∃ N, ∀ i, N ≤ i → s.naturals i=0
  fields : ∀ i, s.fieldSpace ≤ i → s.fields i=0

theorem FiniteMemory.initial {F : Type*} [Zero F] (input : Input F) :
    FiniteMemory (FieldRAM.initial input) := by
  refine ⟨⟨input.naturals.length,?_⟩,?_⟩
  · intro i hi
    simp [FieldRAM.initial,List.getElem?_eq_none hi]
  · intro i hi
    change input.fields[i]?.getD 0=0
    simp [List.getElem?_eq_none hi]

private theorem foldl_touch_mono (a : List ℕ) (n : ℕ) :
    n ≤ a.foldl (fun high i ↦ max high (i+1)) n := by
  induction a generalizing n with
  | nil => rfl
  | cons head rest ih =>
    exact (le_max_left _ _).trans (ih _)

theorem FiniteMemory.nextNat {F : Type*} [Zero F] {s : State F} (hs : FiniteMemory s) (r v : ℕ) :
    FiniteMemory (FieldRAM.nextNat s r v) := by
  obtain ⟨N,hN⟩ := hs.naturals
  refine ⟨⟨max N (r+1),?_⟩,hs.fields⟩
  intro i hi
  have rne : i≠r := by omega
  change Function.update s.naturals r v i=0
  rw [Function.update_of_ne rne,hN i (by omega)]

theorem FiniteMemory.touch {F : Type*} [Zero F] {s : State F} (hs : FiniteMemory s) (a : List ℕ) :
    FiniteMemory (FieldRAM.touch s a) :=
  ⟨hs.naturals, fun i hi ↦ hs.fields i ((foldl_touch_mono a s.fieldSpace).trans hi)⟩

theorem FiniteMemory.nextField {F : Type*} [Zero F] {s : State F} (hs : FiniteMemory s)
    (dst : ℕ) (v : F) (addrs : List ℕ) (charge : ℕ) :
    FiniteMemory (FieldRAM.nextField s dst v addrs charge) := by
  refine ⟨hs.naturals,?_⟩
  intro i hi
  change addrs.foldl (fun high a ↦ max high (a+1)) (max s.fieldSpace (dst+1)) ≤ i at hi
  have bound := (foldl_touch_mono addrs (max s.fieldSpace (dst+1))).trans hi
  have different : i≠dst := by omega
  change Function.update s.fields dst v i=0
  rw [Function.update_of_ne different,hs.fields i (by omega)]

theorem FiniteMemory.step {F : Type*} [Ring F] (code : FieldRAM.Program) {s : State F}
    (hs : FiniteMemory s) : FiniteMemory (FieldRAM.step code s) := by
  classical
  by_cases live : s.status=.running
  · cases found : code[s.pc]? with
    | none => simpa [FieldRAM.step,live,found] using (show FiniteMemory {s with status:=.fault} from ⟨hs.naturals,hs.fields⟩)
    | some op =>
      cases op <;> simp only [FieldRAM.step,live,ne_eq,not_true_eq_false,if_false,found]
      all_goals first
        | exact ⟨hs.naturals,hs.fields⟩
        | exact hs.nextNat _ _
        | exact hs.nextField _ _ _ _
        | exact FiniteMemory.touch ⟨hs.naturals,hs.fields⟩ _
        | (split <;> first | exact hs.nextField _ _ _ _ | exact ⟨hs.naturals,hs.fields⟩)
        | (exact ⟨hs.naturals,fun i hi ↦ hs.fields i ((le_max_left _ _).trans hi)⟩)
  · simpa [FieldRAM.step,live] using hs

theorem FiniteMemory.iterate {F : Type*} [Ring F] (code : FieldRAM.Program) {s : State F}
    (hs : FiniteMemory s) (n : ℕ) : FiniteMemory ((FieldRAM.step code)^[n] s) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step code


end ANTLocal.Ch20.EDFMachine
end
