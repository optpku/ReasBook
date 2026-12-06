/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- The real entry at PC zero is separate from the live control loop. -/
def PositiveTarget : FieldRAM.Instr → Prop
  | .branchNatEq _ _ yes no | .branchNatLt _ _ yes no | .branchFieldZero _ yes no =>
      0 < yes ∧ 0 < no
  | .jump target => 0 < target
  | _ => True

def PositiveTape (code : FieldRAM.Program) : Prop :=
  ∀ i, 0 < i → ∀ op, code[i]? = some op → PositiveTarget op

/-- The artificial entry runs only in the proof of a deterministic subroutine.
The real tape is unchanged at every positive program counter. -/
def shadowTape (code : FieldRAM.Program) (entry : ℕ) : FieldRAM.Program :=
  .jump entry :: code.drop 1

theorem shadowTape_fetch (code : FieldRAM.Program) (entry i : ℕ) (hi : 0 < i) :
    (shadowTape code entry)[i]? = code[i]? := by
  cases i with
  | zero => omega
  | succ i =>
    simp [shadowTape, List.getElem?_drop, Nat.add_comm]

/-- Seed a deterministic proof from the represented portion of a live state. -/
def shadowInput {F : Type*} (s : State F) (naturals : ℕ) : Input F :=
  ⟨List.ofFn (fun i : Fin naturals => s.naturals i.val),
    List.ofFn (fun i : Fin s.fieldSpace => s.fields i.val)⟩

def withPriorCharge {F : Type*} (ops : ℕ) (s : State F) : State F :=
  { s with fieldOps := s.fieldOps+ops }

theorem step_pc_positive {F : Type*} [Ring F] (code : FieldRAM.Program) (s : State F)
    (safe : PositiveTape code) (pc : 0 < s.pc) :
    0 < (FieldRAM.step code s).pc := by
  by_cases live : s.status = .running
  · cases found : code[s.pc]? with
    | none => simpa [FieldRAM.step, live, found] using pc
    | some op =>
      have valid := safe s.pc pc op found
      cases op <;> simp [FieldRAM.step, live, found, nextNat, nextField, touch, PositiveTarget] at valid ⊢
      all_goals first | exact valid | exact pc | (split <;> simp_all)
  · simpa [FieldRAM.step, live] using pc

theorem step_prior_charge {F : Type*} [Ring F] (code : FieldRAM.Program)
    (s : State F) (ops : ℕ) :
    FieldRAM.step code (withPriorCharge ops s) = withPriorCharge ops (FieldRAM.step code s) := by
  classical
  by_cases live : s.status = .running
  · cases found : code[s.pc]? with
    | none => simp [FieldRAM.step, withPriorCharge, live, found]
    | some op =>
      cases op <;> simp [FieldRAM.step, withPriorCharge, live, found, nextNat, nextField, touch,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      all_goals split <;> simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · simp [FieldRAM.step,withPriorCharge,live]

theorem shadow_seed {F : Type*} [Ring F] (code : FieldRAM.Program) (s : State F) (N : ℕ)
    (running : s.status = .running)
    (natZero : ∀ i, N ≤ i → s.naturals i=0)
    (fieldZero : ∀ i, s.fieldSpace ≤ i → s.fields i=0) :
    FieldRAM.run (shadowTape code s.pc) (shadowInput s N) 1 = {s with fieldOps := 0} := by
  have naturals : (FieldRAM.initial (shadowInput s N)).naturals = s.naturals := by
    funext i
    by_cases hi : i < N
    · simp [FieldRAM.initial,shadowInput,List.getElem?_ofFn,hi]
    · simp [FieldRAM.initial,shadowInput,List.getElem?_ofFn,hi,natZero i (by omega)]
  have fields : (FieldRAM.initial (shadowInput s N)).fields = s.fields := by
    funext i
    by_cases hi : i < s.fieldSpace
    · simp [FieldRAM.initial,shadowInput,List.getElem?_ofFn,hi]
    · simp [FieldRAM.initial,shadowInput,List.getElem?_ofFn,hi,fieldZero i (by omega)]
  cases s
  simp_all [FieldRAM.run, FieldRAM.step, FieldRAM.initial, shadowInput, shadowTape]

theorem shadow_step {F : Type*} [Ring F] (code : FieldRAM.Program) (entry : ℕ) (s : State F)
    (pc : 0 < s.pc) :
    FieldRAM.step (shadowTape code entry) s = FieldRAM.step code s := by
  unfold FieldRAM.step
  rw [shadowTape_fetch code entry _ pc]

theorem shadow_from_state {F : Type*} [Ring F] (code : FieldRAM.Program) (s : State F) (N fuel : ℕ)
    (safe : PositiveTape code) (pc : 0 < s.pc) (running : s.status = .running)
    (natZero : ∀ i, N ≤ i → s.naturals i=0)
    (fieldZero : ∀ i, s.fieldSpace ≤ i → s.fields i=0) :
    (FieldRAM.step code)^[fuel] s =
      withPriorCharge s.fieldOps (FieldRAM.run (shadowTape code s.pc) (shadowInput s N) (1+fuel)) := by
  have hs : ∀ fuel, 0 < ((FieldRAM.step code)^[fuel] s).pc := by
    intro fuel
    induction fuel with
    | zero => exact pc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_pc_positive code _ safe ih
  induction fuel with
  | zero =>
    change s=withPriorCharge s.fieldOps (FieldRAM.run (shadowTape code s.pc) (shadowInput s N) 1)
    rw [shadow_seed code s N running natZero fieldZero]
    cases s
    simp [withPriorCharge]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_succ, FieldRAM.run, ← step_prior_charge, ← shadow_step code s.pc]
    · rw [ih]
    · exact hs n

end ANTLocal.Ch20.EDFMachine
end
