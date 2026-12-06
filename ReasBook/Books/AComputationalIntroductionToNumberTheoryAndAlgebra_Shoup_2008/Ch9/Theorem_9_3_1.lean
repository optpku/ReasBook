/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Theorem_9_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRNSampling
public import Mathlib.Data.Nat.Log
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

namespace RN

open ANTLocal
open ANTLocal.IntRAM (Memory Operand Destination Comparison Arithmetic)

def store (dst : Destination) (value : Operand) : RandomIntRAM.Instr :=
  .deterministic (.arithmetic .add value (.constant 0) dst)

def write (dst : ℕ) (value : Operand) : RandomIntRAM.Instr :=
  store (.direct dst) value

def update (op : Arithmetic) (dst : ℕ) (a b : Operand) : RandomIntRAM.Instr :=
  .deterministic (.arithmetic op a b (.direct dst))

def incr (dst : ℕ) (byVal : ℤ := 1) : RandomIntRAM.Instr :=
  update .add dst (.direct dst) (.constant byVal)

def branch (op : Comparison) (a b : Operand) (target : ℕ) : RandomIntRAM.Instr :=
  .deterministic (.branch op a b target)

def jump (target : ℕ) : RandomIntRAM.Instr :=
  branch .eq (.constant 0) (.constant 0) target

def idle : RandomIntRAM.Instr := write 3 (.direct 3)

/-- RN samples a width equal to the supplied binary input length. It uses
registers 0–9 and two disjoint scratch arrays above the serialized input. For a power
of two, this width is one greater than the exact width of the source probability estimate. -/
def program : RandomIntRAM.Program :=
  [
    -- Copy input digits away from the reusable register addresses.
    write 0 (.constant 3),                                           -- 0
    update .add 1 (.direct 2) (.constant 32),                        -- 1
    incr 2 3,                                                       -- 2
    branch .eq (.direct 0) (.direct 2) 8,                            -- 3
    store (.indirect 1) (.indirect 0),                               -- 4
    incr 0,                                                         -- 5
    incr 1,                                                         -- 6
    jump 3,                                                         -- 7
    incr 2 (-3),                                                    -- 8
    update .add 4 (.direct 2) (.constant 32),                        -- 9
    update .add 5 (.direct 4) (.direct 2),                           -- 10
    jump 12,                                                        -- 11

    -- Start a trial. Preserve the width and the input and candidate bases.
    write 0 (.direct 4),                                            -- 12
    write 1 (.direct 5),                                            -- 13
    write 3 (.constant 0),                                          -- 14
    write 6 (.constant 1),                                          -- 15
    write 8 (.constant 0),                                          -- 16

    -- At each bit, update significant length and the sign of the comparison.
    branch .eq (.direct 3) (.direct 2) 31,                           -- 17
    .bit (.indirect 1),                                             -- 18
    incr 3,                                                         -- 19
    update .sub 9 (.direct 3) (.direct 6),                           -- 20
    update .mul 9 (.direct 9) (.indirect 1),                         -- 21
    update .add 6 (.direct 6) (.direct 9),                           -- 22
    update .sub 7 (.indirect 1) (.indirect 0),                       -- 23
    update .mul 9 (.direct 7) (.direct 7),                           -- 24
    update .sub 9 (.constant 1) (.direct 9),                         -- 25
    update .mul 8 (.direct 8) (.direct 9),                           -- 26
    update .add 8 (.direct 8) (.direct 7),                           -- 27
    incr 0,                                                         -- 28
    incr 1,                                                         -- 29
    jump 17,                                                        -- 30

    branch .lt (.direct 8) (.constant 0) 45,                         -- 31

    -- Rejection. Match the fixed instruction count of the output path.
    write 3 (.constant 0),                                          -- 32
    branch .eq (.direct 3) (.direct 2) 38,                           -- 33
    incr 3,                                                         -- 34
    idle,                                                           -- 35
    idle,                                                           -- 36
    jump 33,                                                        -- 37
    idle,                                                           -- 38
    idle,                                                           -- 39
    idle,                                                           -- 40
    idle,                                                           -- 41
    idle,                                                           -- 42
    idle,                                                           -- 43
    jump 12,                                                        -- 44

    -- Save the canonical digit count immediately after the full candidate
    -- buffer. Copying padded digits is harmless beyond the encoded prefix.
    store (.indirect 1) (.direct 6),                                 -- 45
    write 0 (.constant 3),                                          -- 46
    write 1 (.direct 5),                                            -- 47
    incr 2 3,                                                       -- 48
    branch .eq (.direct 0) (.direct 2) 54,                           -- 49
    store (.indirect 0) (.indirect 1),                               -- 50
    incr 0,                                                         -- 51
    incr 1,                                                         -- 52
    jump 49,                                                        -- 53
    write 2 (.indirect 1),                                          -- 54
    write 0 (.constant 1),                                          -- 55
    write 1 (.constant 0),                                          -- 56
    .deterministic .halt                                            -- 57
  ]

theorem program_noOracle : RandomIntRAM.NoOracle program := by
  intro key start length output
  simp [program, store, write, update, incr, branch, jump, idle]

private theorem program_at_ne_oracle (pc key : ℕ) (start length output : Operand) :
    program.getD pc (.deterministic .halt) ≠ .oracle key start length output := by
  intro h
  by_cases hc : pc < program.length
  · rw [← List.getElem_eq_getD (h := hc)] at h
    exact program_noOracle key start length output (h ▸ List.getElem_mem hc)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hc)] at h

/-- Resolve the next requested fair bit; any supplied bit at a deterministic
instruction is ignored. The resulting state is the result of that path. -/
def pathStep (b : Fin 2) (s : RandomIntRAM.State) : RandomIntRAM.State :=
  if s.status ≠ .running then s else
    match program.getD s.core.pc (.deterministic .halt) with
    | .deterministic .halt => ⟨s.core, .done, s.time + 1⟩
    | .deterministic _ =>
      match IntRAM.step (RandomIntRAM.deterministicCode program) s.core with
      | some next => ⟨next, .running, s.time + 1⟩
      | none => RandomIntRAM.fault s
    | .bit dst =>
      match IntRAM.address s.core.memory dst with
      | some a => ⟨⟨s.core.pc + 1, Function.update s.core.memory a (b.val : ℤ)⟩, .running, s.time + 1⟩
      | none => RandomIntRAM.fault s
    | .oracle _ _ _ _ => RandomIntRAM.fault s

theorem step_eq_map_pathStep (s : RandomIntRAM.State) :
    RandomIntRAM.step program RandomIntRAM.noOracles s =
      (PMF.uniformOfFintype (Fin 2)).map (fun b ↦ pathStep b s) := by
  classical
  have hconstant (u : RandomIntRAM.State) :
      PMF.pure u = (PMF.uniformOfFintype (Fin 2)).map (fun _ ↦ u) := by
    rw [show (fun _ : Fin 2 ↦ u) = Function.const (Fin 2) u from rfl, PMF.map_const]
  by_cases hs : s.status ≠ .running
  · simp only [RandomIntRAM.step, pathStep, if_pos hs]
    exact hconstant _
  · simp only [RandomIntRAM.step, pathStep, if_neg hs]
    cases he : program.getD s.core.pc (.deterministic .halt) with
    | deterministic i =>
      cases i <;> first
        | exact hconstant _
        | cases h : IntRAM.step (RandomIntRAM.deterministicCode program) s.core <;>
          simpa only [h] using hconstant _
    | bit dst =>
      cases h : IntRAM.address s.core.memory dst with
      | none => simpa only [h] using hconstant _
      | some a => simp [h]
    | oracle key start length output =>
      exact (program_at_ne_oracle _ _ _ _ _ he).elim

/-- Execute the path indexed by instruction time. The only effective bit in a
14-instruction sampling block is the bit supplied at offset 1. -/
def pathRun (bits : ℕ → Fin 2) (s : RandomIntRAM.State) : ℕ → RandomIntRAM.State
  | 0 => s
  | n + 1 => pathStep (bits n) (pathRun bits s n)

theorem pathRun_add (bits : ℕ → Fin 2) (s : RandomIntRAM.State) (a b : ℕ) :
    pathRun bits s (a + b) = pathRun (fun i ↦ bits (a + i)) (pathRun bits s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change pathStep (bits (a + b)) (pathRun bits s (a + b)) =
      pathStep (bits (a + b)) (pathRun (fun i ↦ bits (a + i)) (pathRun bits s a) b)
    rw [ih]

def running (pc : ℕ) (m : Memory) (t : ℕ) : RandomIntRAM.State :=
  ⟨⟨pc, m⟩, .running, t⟩

private theorem pathStep_done (b : Fin 2) (s : RandomIntRAM.State) (hs : s.status = .done) :
    pathStep b s = s := by simp [pathStep, hs]

theorem pathRun_done (bits : ℕ → Fin 2) (s : RandomIntRAM.State) (hs : s.status = .done) (n : ℕ) :
    pathRun bits s n = s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pathRun, ih, pathStep_done _ _ hs]

/-- The first three instructions initialize the two copy pointers and the
exclusive limit, without modifying any digit cell. -/
theorem pathRun_copy_input_setup (bits : ℕ → Fin 2) (m : Memory) (t : ℕ) :
    pathRun bits (running 0 m t) 3 =
      running 3 (Function.update (Function.update (Function.update m 0 3) 1 (m 2 + 32)) 2
        (m 2 + 3)) (t + 3) := by
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump, idle,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic]

/-- Start a trial using the saved input and candidate buffer bases. -/
theorem pathRun_trial_setup (bits : ℕ → Fin 2) (m : Memory) (t : ℕ) :
    pathRun bits (running 12 m t) 5 =
      running 17 (Function.update (Function.update (Function.update (Function.update
        (Function.update m 0 (m 4)) 1 (m 5)) 3 0) 6 1) 8 0) (t + 5) := by
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump, idle,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic]

/-- One copying iteration preserves both pointers until the old digit has
been transferred, then advances both. -/
theorem pathRun_copy_input_step (bits : ℕ → Fin 2) (m : Memory) (t src dst : ℕ)
    (hsrc : m 0 = src) (hdst : m 1 = dst) (hd : 3 ≤ dst) (hne : m 0 ≠ m 2) :
    pathRun bits (running 3 m t) 5 =
      running 3 (Function.update (Function.update (Function.update m dst (m src)) 0
        (src + 1 : ℤ)) 1 (dst + 1 : ℤ)) (t + 5) := by
  have d0 : 0 ≠ dst := by omega
  have d1 : 1 ≠ dst := by omega
  have hn : (src : ℤ) ≠ m 2 := by simpa only [hsrc] using hne
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison, hsrc, hdst, hn, d0, d1]

/-- The concrete register and digit updates of one 14-instruction sample
block. The digit is the only non-deterministic input to this block. -/
def sampleMemory (m : Memory) (src dst : ℕ) (b : Fin 2) : Memory := by
  let v : ℤ := b.val
  let d := v - m src
  let i := m 3 + 1
  let c := m 6 + (i - m 6) * v
  let cmp := m 8 * (1 - d*d) + d
  let m₁ := Function.update m dst v
  let m₂ := Function.update m₁ 3 i
  let m₃ := Function.update m₂ 9 (i - m 6)
  let m₄ := Function.update m₃ 9 ((i - m 6) * v)
  let m₅ := Function.update m₄ 6 c
  let m₆ := Function.update m₅ 7 d
  let m₇ := Function.update m₆ 9 (d*d)
  let m₈ := Function.update m₇ 9 (1 - d*d)
  let m₉ := Function.update m₈ 8 (m 8 * (1 - d*d))
  let m₁₀ := Function.update m₉ 8 cmp
  let m₁₁ := Function.update m₁₀ 0 (src + 1 : ℤ)
  exact Function.update m₁₁ 1 (dst + 1 : ℤ)

theorem pathRun_sample_step (bits : ℕ → Fin 2) (m : Memory) (t src dst : ℕ)
    (hsrc : m 0 = src) (hdst : m 1 = dst) (hs : 32 ≤ src) (hd : 32 ≤ dst)
    (hsd : src ≠ dst) (hne : m 3 ≠ m 2) :
    pathRun bits (running 17 m t) 14 =
      running 17 (sampleMemory m src dst (bits 1)) (t + 14) := by
  have d0 : 0 ≠ dst := by omega
  have d1 : 1 ≠ dst := by omega
  have d2 : 2 ≠ dst := by omega
  have d3 : 3 ≠ dst := by omega
  have d4 : 4 ≠ dst := by omega
  have d5 : 5 ≠ dst := by omega
  have d6 : 6 ≠ dst := by omega
  have d7 : 7 ≠ dst := by omega
  have d8 : 8 ≠ dst := by omega
  have d9 : 9 ≠ dst := by omega
  have s3 : src ≠ 3 := by omega
  have s9 : src ≠ 9 := by omega
  have s6 : src ≠ 6 := by omega
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison, hsrc, hdst, hne, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9,
    s3, s9, s6, hsd, d3.symm, d9.symm, d6.symm, sampleMemory]

/-- The rejection padding consumes five instructions per state of its
counter and only updates that counter. -/
theorem pathRun_reject_pad_step (bits : ℕ → Fin 2) (m : Memory) (t : ℕ)
    (hne : m 3 ≠ m 2) :
    pathRun bits (running 33 m t) 5 =
      running 33 (Function.update (Function.update (Function.update m 3 (m 3 + 1)) 3
        (m 3 + 1)) 3 (m 3 + 1)) (t + 5) := by
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump, idle,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison, hne]

/-- Copy one candidate bit into its final output position. -/
theorem pathRun_copy_output_step (bits : ℕ → Fin 2) (m : Memory) (t src dst : ℕ)
    (hsrc : m 1 = src) (hdst : m 0 = dst) (hd : 3 ≤ dst) (hne : m 0 ≠ m 2) :
    pathRun bits (running 49 m t) 5 =
      running 49 (Function.update (Function.update (Function.update m dst (m src)) 0
        (dst + 1 : ℤ)) 1 (src + 1 : ℤ)) (t + 5) := by
  have d0 : 0 ≠ dst := by omega
  have d1 : 1 ≠ dst := by omega
  have hn : (dst : ℤ) ≠ m 2 := by simpa only [hdst] using hne
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison, hsrc, hdst, hn, d0, d1]

/-- Straight-line specification of an instruction-aligned sampling prefix.
Only tape positions 14i+1 are read. -/
def sampleLoopMemory (m : Memory) (src dst : ℕ) (tape : ℕ → Fin 2) : ℕ → Memory
  | 0 => m
  | i + 1 => sampleMemory (sampleLoopMemory m src dst tape i) (src + i) (dst + i) (tape (14*i + 1))

private theorem sampleMemory_control (m : Memory) (src dst : ℕ) (b : Fin 2)
    (hDst : 32 ≤ dst) :
    sampleMemory m src dst b 0 = (src + 1 : ℤ) ∧
    sampleMemory m src dst b 1 = (dst + 1 : ℤ) ∧
    sampleMemory m src dst b 2 = m 2 ∧ sampleMemory m src dst b 3 = m 3 + 1 ∧
    sampleMemory m src dst b 4 = m 4 ∧ sampleMemory m src dst b 5 = m 5 := by
  have d2 : 2 ≠ dst := by omega
  have d4 : 4 ≠ dst := by omega
  have d5 : 5 ≠ dst := by omega
  simp [sampleMemory, d2, d4, d5]

theorem sampleLoopMemory_control (m : Memory) (src dst : ℕ) (tape : ℕ → Fin 2) (k : ℕ)
    (hDst : 32 ≤ dst) (hsrc : m 0 = src) (hdst : m 1 = dst) (hindex : m 3 = 0) :
    sampleLoopMemory m src dst tape k 0 = (src : ℤ) + k ∧
    sampleLoopMemory m src dst tape k 1 = (dst : ℤ) + k ∧
    sampleLoopMemory m src dst tape k 2 = m 2 ∧
    sampleLoopMemory m src dst tape k 3 = (k : ℤ) ∧
    sampleLoopMemory m src dst tape k 4 = m 4 ∧
    sampleLoopMemory m src dst tape k 5 = m 5 := by
  induction k with
  | zero => simp [sampleLoopMemory, hsrc, hdst, hindex]
  | succ k ih =>
    have h := sampleMemory_control (sampleLoopMemory m src dst tape k) (src + k) (dst + k)
      (tape (14*k + 1)) (by omega)
    simp only [sampleLoopMemory]
    push_cast at h ⊢
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    exact ⟨by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h.1,
      by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h.2.1,
      h.2.2.1.trans ih.2.2.1, h.2.2.2.1.trans (by rw [ih.2.2.2.1]),
      h.2.2.2.2.1.trans ih.2.2.2.2.1, h.2.2.2.2.2.trans ih.2.2.2.2.2⟩

/-- The actual machine executes (k) sampling rounds of fourteen instructions
for (kleq w), reading one fresh bit of the tape per round. -/
theorem pathRun_sample_loop (tape : ℕ → Fin 2) (m : Memory) (time src dst w k : ℕ)
    (hSrc : 32 ≤ src) (hDst : 32 ≤ dst) (hne : src ≠ dst) (hk : k ≤ w)
    (hsrc : m 0 = src) (hdst : m 1 = dst) (hlimit : m 2 = w) (hindex : m 3 = 0) :
    pathRun tape (running 17 m time) (14*k) =
      running 17 (sampleLoopMemory m src dst tape k) (time + 14*k) := by
  induction k with
  | zero => simp [pathRun, sampleLoopMemory]
  | succ k ih =>
    rw [show 14 * (k + 1) = 14*k + 14 by omega, pathRun_add, ih (by omega)]
    let m₀ := sampleLoopMemory m src dst tape k
    have hc := sampleLoopMemory_control m src dst tape k hDst hsrc hdst hindex
    have hs : m₀ 0 = (src + k : ℕ) := by simpa only [Nat.cast_add] using hc.1
    have hd : m₀ 1 = (dst + k : ℕ) := by simpa only [Nat.cast_add] using hc.2.1
    have hn : m₀ 3 ≠ m₀ 2 := by
      change sampleLoopMemory m src dst tape k 3 ≠ sampleLoopMemory m src dst tape k 2
      rw [hc.2.2.2.1, hc.2.2.1, hlimit]
      exact_mod_cast (show k ≠ w by omega)
    rw [pathRun_sample_step _ m₀ _ (src+k) (dst+k) hs hd (by omega) (by omega) (by omega) hn]
    simp only [sampleLoopMemory, m₀, add_assoc]

/-- Stop scanning exactly when its counter reaches the input width. -/
theorem pathRun_sample_exit (tape : ℕ → Fin 2) (m : Memory) (time : ℕ)
    (hlimit : m 3 = m 2) : pathRun tape (running 17 m time) 1 = running 31 m (time + 1) := by
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison, hlimit]

/-- The final comparison register chooses acceptance precisely when negative. -/
theorem pathRun_verdict_branch (tape : ℕ → Fin 2) (m : Memory) (time : ℕ) :
    pathRun tape (running 31 m time) 1 =
      running (if m 8 < 0 then 45 else 32) m (time + 1) := by
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison]

def copiedPrefix (m : Memory) (src dst n : ℕ) : Memory :=
  fun i ↦ if dst ≤ i ∧ i < dst + n then m (src + (i - dst)) else m i

def copyPC (output : Bool) : ℕ := if output then 49 else 3

def firstPointer (output : Bool) (src dst : ℕ) : ℕ := if output then dst else src

def secondPointer (output : Bool) (src dst : ℕ) : ℕ := if output then src else dst

def copyMemory (output : Bool) (m : Memory) (src dst n : ℕ) : Memory :=
  Function.update (Function.update (copiedPrefix m src dst n) 0
    (firstPointer output src dst + n : ℕ)) 1 (secondPointer output src dst + n : ℕ)

private theorem copyMemory_advance (out : Bool) (m : Memory) (src dst k : ℕ) (hdst : 3 ≤ dst) :
    Function.update (Function.update (Function.update (copyMemory out m src dst k) (dst + k)
      (m (src + k))) 0 ((firstPointer out src dst + k + 1 : ℕ) : ℤ)) 1
      ((secondPointer out src dst + k + 1 : ℕ) : ℤ) = copyMemory out m src dst (k + 1) := by
  funext j
  by_cases h0 : j = 0
  · subst j
    simp [copyMemory, Nat.add_assoc]
  · by_cases h1 : j = 1
    · subst j
      simp [copyMemory, Nat.add_assoc]
    · by_cases hEq : j = dst + k
      · subst j
        have hn : dst + k < dst + (k + 1) := by omega
        simp only [copyMemory, Function.update_of_ne h0, Function.update_of_ne h1, Function.update_self]
        simp [copiedPrefix, hn]
      · have hn : (dst ≤ j ∧ j < dst + (k + 1)) ↔ (dst ≤ j ∧ j < dst + k) := by omega
        simp [copyMemory, copiedPrefix, h0, h1, hEq, hn]

/-- Both copy loops consume five instructions per digit, preserving unused
input and output buffers by their address disjointness. -/
theorem pathRun_copy_loop (out : Bool) (tape : ℕ → Fin 2) (m : Memory)
    (time src dst w k : ℕ) (hsrc : 3 ≤ src) (hdst : 3 ≤ dst)
    (hdisjoint : src + w ≤ dst ∨ dst + w ≤ src) (hk : k ≤ w)
    (hp0 : m 0 = firstPointer out src dst) (hp1 : m 1 = secondPointer out src dst)
    (hlimit : m 2 = (firstPointer out src dst + w : ℕ)) :
    pathRun tape (running (copyPC out) m time) (5 * k) =
      running (copyPC out) (copyMemory out m src dst k) (time + 5*k) := by
  induction k with
  | zero =>
    have hm : copiedPrefix m src dst 0 = m := by
      funext i
      unfold copiedPrefix
      split
      · omega
      · rfl
    simp [pathRun, copyMemory, hm, ← hp0, ← hp1]
  | succ k ih =>
    rw [show 5 * (k + 1) = 5*k + 5 by omega, pathRun_add, ih (by omega)]
    let cur := copyMemory out m src dst k
    have h0 : cur 0 = (firstPointer out src dst + k : ℕ) := by simp [cur, copyMemory]
    have h1 : cur 1 = (secondPointer out src dst + k : ℕ) := by simp [cur, copyMemory]
    have h2 : cur 2 = m 2 := by
      simp [cur, copyMemory, copiedPrefix, show ¬ dst ≤ 2 by omega]
    have hn : cur 0 ≠ cur 2 := by
      rw [h0, h2, hlimit]
      exact_mod_cast (show firstPointer out src dst + k ≠ firstPointer out src dst + w by omega)
    have hs : cur (src + k) = m (src + k) := by
      have h0' : src + k ≠ 0 := by omega
      have h1' : src + k ≠ 1 := by omega
      have hnc : ¬ (dst ≤ src + k ∧ src + k < dst + k) := by omega
      simp only [cur, copyMemory, Function.update_of_ne h0', Function.update_of_ne h1']
      rw [copiedPrefix, if_neg hnc]
    have hStep :
        pathRun (fun i ↦ tape (5*k + i)) (running (copyPC out) cur (time + 5*k)) 5 =
        running (copyPC out) (Function.update (Function.update
          (Function.update cur (dst + k) (cur (src + k))) 0
          ((firstPointer out src dst + k + 1 : ℕ) : ℤ)) 1
          ((secondPointer out src dst + k + 1 : ℕ) : ℤ)) (time + 5*k + 5) := by
      cases out with
      | false =>
        simpa only [copyPC, firstPointer, secondPointer, Bool.false_eq_true, if_false, Nat.cast_add,
          Nat.cast_one] using
          pathRun_copy_input_step _ cur _ (src+k) (dst+k) h0 h1 (by omega) hn
      | true =>
        simpa only [copyPC, firstPointer, secondPointer, if_true, Nat.cast_add, Nat.cast_one] using
          pathRun_copy_output_step _ cur _ (src+k) (dst+k) h1 h0 (by omega) hn
    rw [hStep, hs, copyMemory_advance out m src dst k hdst]
    rw [add_assoc]

private theorem pathRun_reject_pad_loop (tape : ℕ → Fin 2) (m : Memory) (time w k : ℕ)
    (hm2 : m 2 = w) (hm3 : m 3 = 0) (hk : k ≤ w) :
    pathRun tape (running 33 m time) (5*k) =
      running 33 (Function.update m 3 (k : ℤ)) (time + 5*k) := by
  induction k with
  | zero => simp [pathRun, ← hm3]
  | succ k ih =>
    rw [show 5 * (k + 1) = 5*k + 5 by omega, pathRun_add, ih (by omega)]
    let cur := Function.update m 3 (k : ℤ)
    have hn : cur 3 ≠ cur 2 := by
      have hk' : (k : ℤ) ≠ w := by exact_mod_cast (show k ≠ w by omega)
      simpa [cur, hm2] using hk'
    rw [pathRun_reject_pad_step _ _ _ hn]
    simp [cur, add_assoc]

private theorem pathRun_reject_pad_exit (tape : ℕ → Fin 2) (m : Memory) (time : ℕ)
    (h : m 3 = m 2) : pathRun tape (running 33 m time) 8 = running 12 m (time + 8) := by
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump, idle,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison, h]

/-- After a rejection, the next attempt starts at PC12. Only the loop counter
is changed by the padding interval, which consumes the same time as acceptance. -/
theorem pathRun_reject (tape : ℕ → Fin 2) (m : Memory) (time w : ℕ) (hw : m 2 = w) :
    pathRun tape (running 32 m time) (5*w + 9) =
      running 12 (Function.update m 3 (w : ℤ)) (time + (5*w + 9)) := by
  let cur := Function.update m 3 0
  have hinit : pathRun tape (running 32 m time) 1 = running 33 cur (time+1) := by
    simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
      RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, cur]
  have hc2 : cur 2 = w := by simp [cur, hw]
  have hc3 : cur 3 = 0 := by simp [cur]
  have hend : Function.update cur 3 (w : ℤ) 3 = Function.update cur 3 (w : ℤ) 2 := by
    simp [cur, hw]
  rw [show 5*w + 9 = (1+5*w) + 8 by omega, pathRun_add _ _ (1+5*w) 8,
    pathRun_add _ _ 1 (5*w), hinit, pathRun_reject_pad_loop _ cur _ w w hc2 hc3 le_rfl,
    pathRun_reject_pad_exit _ _ _ hend]
  simp [cur, add_assoc]

def inputBits (m : ℕ) : List ℕ := Nat.digits 2 m

theorem inputBits_length (m : ℕ) : (inputBits m).length = m.size := by
  rw [inputBits, Nat.digits_two_eq_bits, List.length_map, Nat.size_eq_bits_len]

/-- The live state at the start of every trial. All other registers and
candidate cells may retain bits from earlier trials. -/
def Ready (m : ℕ) (s : RandomIntRAM.State) : Prop :=
  s.status = .running ∧ s.core.pc = 12 ∧
  s.core.memory 2 = m.size ∧
  s.core.memory 4 = (m.size + 32 : ℕ) ∧
  s.core.memory 5 = (2 * m.size + 32 : ℕ) ∧
  ∀ i < m.size, s.core.memory (m.size + 32 + i) = ((inputBits m)[i]?.getD 0 : ℕ)

private theorem serialized_input_width (m : ℕ) (hm : 0 < m) :
    IntRAM.inputMemory [(m : ℤ)] 2 = (m.size : ℤ) := by
  have hlen : (Nat.digits 2 m).length = m.size := inputBits_length m
  simp [IntRAM.inputMemory, IntRAM.serialize, IntRAM.serializeInteger, IntRAM.binaryDigits,
    hm.ne', hlen]

private theorem serialized_input_digit (m i : ℕ) (hm : 0 < m) :
    IntRAM.inputMemory [(m : ℤ)] (3+i) = ((inputBits m)[i]?.getD 0 : ℕ) := by
  have hi : 3+i = i+1+1+1 := by omega
  rw [hi]
  simp [IntRAM.inputMemory, IntRAM.serialize, IntRAM.serializeInteger, IntRAM.binaryDigits,
    hm.ne', inputBits, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (Nat.digits 2 m)[i]? <;> simp [h]

def finishInput (m : Memory) : Memory :=
  Function.update (Function.update (Function.update m 2 (m 2 - 3)) 4 (m 2 - 3 + 32)) 5
    (m 2 - 3 + 32 + (m 2 - 3))

private theorem pathRun_copy_input_exit (tape : ℕ → Fin 2) (m : Memory) (time : ℕ)
    (h : m 0 = m 2) :
    pathRun tape (running 3 m time) 5 = running 12 (finishInput m) (time+5) := by
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison, h, finishInput, sub_eq_add_neg]

/-- Initial copying keeps the input digits exact and sets up the trial
in (5,\mathrm{size}(m)+8) instructions. -/
theorem initial_ready (m : ℕ) (hm : 0 < m) (tape : ℕ → Fin 2) :
    let s := pathRun tape (RandomIntRAM.initial [(m : ℤ)]) (5*m.size+8)
    Ready m s ∧ s.time = 5*m.size+8 := by
  let w := m.size
  let d := w+32
  let I := IntRAM.inputMemory [(m : ℤ)]
  have hi : I 2 = (w : ℤ) := serialized_input_width m hm
  let cur := Function.update (Function.update (Function.update I 0 3) 1 (I 2 + 32)) 2 (I 2 + 3)
  have hc0 : cur 0 = (firstPointer false 3 d : ℕ) := by simp [cur, firstPointer]
  have hc1 : cur 1 = (secondPointer false 3 d : ℕ) := by simp [cur, secondPointer, hi, d]
  have hc2 : cur 2 = (firstPointer false 3 d + w : ℕ) := by
    simp [cur, firstPointer, hi, add_comm]
  let endCopy := copyMemory false cur 3 d w
  have endCopy2 : endCopy 2 = cur 2 := by
    simp [endCopy, copyMemory, copiedPrefix, d]
  have hEnd : endCopy 0 = endCopy 2 := by
    rw [endCopy2, hc2]
    simp [endCopy, copyMemory]
  have hSetup : pathRun tape (RandomIntRAM.initial [(m : ℤ)]) 3 = running 3 cur 3 := by
    exact pathRun_copy_input_setup _ _ _
  have hcopy := pathRun_copy_loop false (fun i ↦ tape (3+i)) cur 3 3 d w w
    (by norm_num) (by dsimp [d]; omega) (Or.inl (by dsimp [d]; omega))
    le_rfl hc0 hc1 hc2
  simp only [copyPC, Bool.false_eq_true, if_false] at hcopy
  change Ready m (pathRun tape (RandomIntRAM.initial [(m:ℤ)]) (5*w+8)) ∧ _
  rw [show 5*w+8 = (3+5*w)+5 by omega, pathRun_add _ _ (3+5*w) 5,
    pathRun_add _ _ 3 (5*w), hSetup, hcopy]
  change Ready m (pathRun (fun i ↦ tape (3+5*w+i)) (running 3 endCopy (3+5*w)) 5) ∧ _
  rw [pathRun_copy_input_exit _ _ _ hEnd]
  have hdbase (i : ℕ) : d+i ≠ 2 ∧ d+i ≠ 4 ∧ d+i ≠ 5 ∧ d+i ≠ 0 ∧ d+i ≠ 1 := by
    dsimp [d]
    omega
  have hValue : endCopy 2 = (w:ℤ) + 3 := by
    rw [endCopy2, hc2]
    simp [firstPointer, add_comm]
  refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, by simp [running]⟩
  · change finishInput endCopy 2 = _
    simp [finishInput, hValue, w]
  · change finishInput endCopy 4 = _
    simp [finishInput, hValue, w]
  · change finishInput endCopy 5 = _
    simp only [finishInput, Function.update_self, hValue, add_sub_cancel_right, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    change (w : ℤ) + 32 + w = 2 * w + 32
    ring
  · intro i hi'
    have hiw : i < w := hi'
    have hn := hdbase i
    change finishInput endCopy (d+i) = _
    simp only [finishInput, Function.update_of_ne hn.1, Function.update_of_ne hn.2.1,
      Function.update_of_ne hn.2.2.1, endCopy, copyMemory, Function.update_of_ne hn.2.2.2.1,
      Function.update_of_ne hn.2.2.2.2, copiedPrefix, Nat.le_add_right,
      Nat.add_lt_add_iff_left, hiw, and_self, if_true, Nat.add_sub_cancel_left]
    have h0 : 3+i ≠ 0 := by omega
    have h1 : 3+i ≠ 1 := by omega
    have h2 : 3+i ≠ 2 := by omega
    simp only [cur, Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]
    exact serialized_input_digit m i hm

def startOutput (m : Memory) (lim : ℕ) : Memory :=
  Function.update (Function.update (Function.update (Function.update m lim (m 6)) 0 3) 1 (m 5)) 2
    (m 2 + 3)

private theorem pathRun_copy_output_setup (tape : ℕ → Fin 2) (m : Memory) (time lim : ℕ)
    (hl : m 1 = lim) (hl2 : 10 ≤ lim) :
    pathRun tape (running 45 m time) 4 = running 49 (startOutput m lim) (time+4) := by
  have h5 : 5 ≠ lim := by omega
  have h2 : 2 ≠ lim := by omega
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    startOutput, hl, h5, h2]

def finishOutput (m : Memory) (lim : ℕ) : Memory :=
  Function.update (Function.update (Function.update m 2 (m lim)) 0 1) 1 0

private theorem pathRun_copy_output_exit (tape : ℕ → Fin 2) (m : Memory) (time lim : ℕ)
    (h : m 0 = m 2) (hl : m 1 = lim) :
    pathRun tape (running 49 m time) 5 =
      ⟨⟨57, finishOutput m lim⟩, .done, time + 5⟩ := by
  simp [pathRun, pathStep, running, program, store, write, update, incr, branch, jump,
    RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic,
    IntRAM.comparison, finishOutput, h, hl]

/-- On acceptance, the instructions construct the standard three-cell header
and copy the selected bit vector to the output prefix. -/
theorem pathRun_output (tape : ℕ → Fin 2) (m : Memory) (time w src : ℕ)
    (hsrc : 32 ≤ src) (hdisjoint : w + 3 ≤ src)
    (hw : m 2 = w) (hb : m 5 = src) (hend : m 1 = (src+w : ℕ)) :
    let s := pathRun tape (running 45 m time) (5*w+9)
    s.status = .done ∧ s.time = time + (5*w+9) ∧
    (s.core.memory 0 = 1 ∧ s.core.memory 1 = 0 ∧ s.core.memory 2 = m 6) ∧
    ∀ i < w, s.core.memory (3+i) = m (src+i) := by
  let cur := startOutput m (src+w)
  let final := copyMemory true cur src 3 w
  have h5 : 5 ≠ src+w := by omega
  have h2 : 2 ≠ src+w := by omega
  have hc0 : cur 0 = (firstPointer true src 3 : ℕ) := by simp [cur, startOutput, firstPointer]
  have hc1 : cur 1 = (secondPointer true src 3 : ℕ) := by
    simp [cur, startOutput, secondPointer, hb, h5]
  have hc2 : cur 2 = (firstPointer true src 3 + w : ℕ) := by
    simp [cur, startOutput, firstPointer, hw, h2, add_comm]
  have hf2 : final 2 = cur 2 := by simp [final, copyMemory, copiedPrefix]
  have hDone : final 0 = final 2 := by
    rw [hf2, hc2]
    simp [final, copyMemory]
  have hLim : final 1 = (src+w : ℕ) := by simp [final, copyMemory, secondPointer]
  have hsave : final (src+w) = m 6 := by
    have h0' : src+w ≠ 0 := by omega
    have h1' : src+w ≠ 1 := by omega
    have h2' : src+w ≠ 2 := by omega
    have hnot : ¬ (3 ≤ src+w ∧ src+w < 3+w) := by omega
    simp only [final, copyMemory, Function.update_of_ne h0', Function.update_of_ne h1']
    rw [copiedPrefix, if_neg hnot]
    simp only [cur, startOutput, Function.update_of_ne h0', Function.update_of_ne h1',
      Function.update_of_ne h2', Function.update_self]
  dsimp only
  rw [show 5*w+9 = (4+5*w)+5 by omega, pathRun_add _ _ (4+5*w) 5,
    pathRun_add _ _ 4 (5*w), pathRun_copy_output_setup _ _ _ _ hend (by omega)]
  have hcopy := pathRun_copy_loop true (fun i ↦ tape (4+i)) cur (time+4) src 3 w w
    (by omega) (by norm_num) (Or.inr (by omega)) le_rfl hc0 hc1 hc2
  simp only [copyPC, if_true] at hcopy
  rw [hcopy, pathRun_copy_output_exit _ _ _ _ hDone hLim]
  refine ⟨rfl, by change time + 4 + 5*w + 5 = _; omega, ⟨by simp [finishOutput], by simp [finishOutput],
    by simp [finishOutput, hsave]⟩, ?_⟩
  intro i hi
  have hi0 : 3+i ≠ 0 := by omega
  have hi1 : 3+i ≠ 1 := by omega
  have hi2 : 3+i ≠ 2 := by omega
  have hsrc0 : src+i ≠ 0 := by omega
  have hsrc1 : src+i ≠ 1 := by omega
  have hsrc2 : src+i ≠ 2 := by omega
  have hsrcLim : src+i ≠ src+w := by omega
  change finishOutput final (src+w) (3+i) = _
  simp only [finishOutput, Function.update_of_ne hi0, Function.update_of_ne hi1,
    Function.update_of_ne hi2, final, copyMemory, copiedPrefix, Nat.le_add_right,
    Nat.add_lt_add_iff_left, hi, and_self, if_true, Nat.add_sub_cancel_left, cur, startOutput]
  rw [Function.update_of_ne hsrc2, Function.update_of_ne hsrc1,
    Function.update_of_ne hsrc0, Function.update_of_ne hsrcLim]

/-- Higher cells only receive the current fair bit at the candidate address. -/
theorem sampleMemory_data (m : Memory) (src dst i : ℕ) (b : Fin 2) (hi : 10 ≤ i) :
    sampleMemory m src dst b i = if i = dst then (b.val : ℤ) else m i := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  have h3 : i ≠ 3 := by omega
  have h6 : i ≠ 6 := by omega
  have h7 : i ≠ 7 := by omega
  have h8 : i ≠ 8 := by omega
  have h9 : i ≠ 9 := by omega
  simp only [sampleMemory, Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h3, Function.update_of_ne h6, Function.update_of_ne h7,
    Function.update_of_ne h8, Function.update_of_ne h9, Function.update_apply]

theorem sampleMemory_registers (m : Memory) (src dst : ℕ) (b : Fin 2) :
    let d := (b.val : ℤ) - m src
    sampleMemory m src dst b 6 = m 6 + (m 3 + 1 - m 6) * (b.val : ℤ) ∧
    sampleMemory m src dst b 8 = m 8 * (1 - d*d) + d := by
  simp [sampleMemory]

/-- The significant length register starts at one for the encoding of zero. -/
def scanLength (bits : ℕ → Fin 2) : ℕ → ℤ
  | 0 => 1
  | i+1 => scanLength bits i + ((i : ℤ) + 1 - scanLength bits i) * (bits i).val

/-- The most significant unequal bit encountered so far controls the sign. -/
def scanComparison (mBits : ℕ → ℤ) (bits : ℕ → Fin 2) : ℕ → ℤ
  | 0 => 0
  | i+1 =>
    let d := ((bits i).val : ℤ) - mBits i
    scanComparison mBits bits i * (1 - d*d) + d

/-- Disjoint cached input and candidate arrays give the semantic scan
recurrences for registers 6 and 8 and the actual written bit buffer. -/
theorem sampleLoopMemory_semantics (m : Memory) (src dst w k : ℕ) (tape : ℕ → Fin 2)
    (hSrc : 32 ≤ src) (hDst : 32 ≤ dst) (hsep : src+w ≤ dst) (hk : k ≤ w)
    (hsrc : m 0 = src) (hdst : m 1 = dst) (hindex : m 3 = 0)
    (hlen : m 6 = 1) (hcmp : m 8 = 0) :
    let b := fun j ↦ tape (14*j + 1)
    let endMem := sampleLoopMemory m src dst tape k
    endMem 6 = scanLength b k ∧
    endMem 8 = scanComparison (fun j ↦ m (src+j)) b k ∧
    (∀ j < k, endMem (dst+j) = (b j).val) ∧
    (∀ j < w, endMem (src+j) = m (src+j)) := by
  induction k with
  | zero => simp [sampleLoopMemory, scanLength, scanComparison, hlen, hcmp]
  | succ k ih =>
    obtain ⟨ihL, ihC, ihDst, ihSrc⟩ := ih (by omega)
    let cur := sampleLoopMemory m src dst tape k
    let b : ℕ → Fin 2 := fun j ↦ tape (14*j + 1)
    have hc := sampleLoopMemory_control m src dst tape k hDst hsrc hdst hindex
    have hreg := sampleMemory_registers cur (src+k) (dst+k) (b k)
    change sampleMemory cur (src+k) (dst+k) (b k) 6 = scanLength b (k+1) ∧
      sampleMemory cur (src+k) (dst+k) (b k) 8 = scanComparison (fun j ↦ m (src+j)) b (k+1) ∧
      _ ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h3 : cur 3 = (k : ℤ) := hc.2.2.2.1
      have h6 : cur 6 = scanLength b k := ihL
      rw [hreg.1, h3, h6, scanLength]
    · have hsrc' : cur (src+k) = m (src+k) := ihSrc k (by omega)
      have h8 : cur 8 = scanComparison (fun j ↦ m (src+j)) b k := ihC
      rw [hreg.2, hsrc', h8, scanComparison]
    · intro j hj
      change sampleMemory cur (src+k) (dst+k) (b k) (dst+j) = (b j).val
      rw [sampleMemory_data _ _ _ _ _ (by omega)]
      by_cases h : j = k
      · subst j
        rw [if_pos rfl]
      · rw [if_neg (by omega : dst+j ≠ dst+k)]
        exact ihDst j (by omega)
    · intro j hj
      change sampleMemory cur (src+k) (dst+k) (b k) (src+j) = m (src+j)
      rw [sampleMemory_data _ _ _ _ _ (by omega), if_neg (by omega : src+j ≠ dst+k)]
      exact ihSrc j hj

theorem pathRun_output_eq (tape : ℕ → Fin 2) (m : Memory) (time w src : ℕ)
    (hsrc : 32 ≤ src) (hdisjoint : w + 3 ≤ src)
    (hw : m 2 = w) (hb : m 5 = src) (hend : m 1 = (src+w : ℕ)) :
    pathRun tape (running 45 m time) (5*w+9) =
      ⟨⟨57, finishOutput (copyMemory true (startOutput m (src+w)) src 3 w) (src+w)⟩,
        .done, time + (5*w+9)⟩ := by
  let cur := startOutput m (src+w)
  let final := copyMemory true cur src 3 w
  have h5 : 5 ≠ src+w := by omega
  have h2 : 2 ≠ src+w := by omega
  have hc0 : cur 0 = (firstPointer true src 3 : ℕ) := by simp [cur, startOutput, firstPointer]
  have hc1 : cur 1 = (secondPointer true src 3 : ℕ) := by
    simp [cur, startOutput, secondPointer, hb, h5]
  have hc2 : cur 2 = (firstPointer true src 3 + w : ℕ) := by
    simp [cur, startOutput, firstPointer, hw, h2, add_comm]
  have hf2 : final 2 = cur 2 := by simp [final, copyMemory, copiedPrefix]
  have hDone : final 0 = final 2 := by
    rw [hf2, hc2]
    simp [final, copyMemory]
  have hLim : final 1 = (src+w : ℕ) := by simp [final, copyMemory, secondPointer]
  rw [show 5*w+9 = (4+5*w)+5 by omega, pathRun_add _ _ (4+5*w) 5,
    pathRun_add _ _ 4 (5*w), pathRun_copy_output_setup _ _ _ _ hend (by omega)]
  have hcopy := pathRun_copy_loop true (fun i ↦ tape (4+i)) cur (time+4) src 3 w w
    (by omega) (by norm_num) (Or.inr (by omega)) le_rfl hc0 hc1 hc2
  simp only [copyPC, if_true] at hcopy
  rw [hcopy, pathRun_copy_output_exit _ _ _ _ hDone hLim]
  have ht : time + 4 + 5*w + 5 = time + ((4+5*w)+5) := by omega
  rw [ht]

def trialSteps (w : ℕ) : ℕ := 19*w+16

def trialSetupMemory (m : Memory) : Memory :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update m 0 (m 4)) 1 (m 5)) 3 0) 6 1) 8 0

def trialOffsets (tape : ℕ → Fin 2) (i : ℕ) : Fin 2 := tape (14*i + 6)

def endOfTrial (w src : ℕ) (m : Memory) (time : ℕ) : RandomIntRAM.State :=
  if m 8 < 0 then
    ⟨⟨57, finishOutput (copyMemory true (startOutput m (src+w)) src 3 w) (src+w)⟩,
      .done, time + (5*w+9)⟩
  else
    running 12 (Function.update m 3 (w : ℤ)) (time + (5*w+9))

theorem pathRun_trial_core (tape : ℕ → Fin 2) (m : Memory) (time w : ℕ)
    (h2 : m 2 = w) (h4 : m 4 = (w+32 : ℕ)) (h5 : m 5 = (2*w+32 : ℕ)) :
    let scan := sampleLoopMemory (trialSetupMemory m) (w+32) (2*w+32) (fun i ↦ tape (5+i)) w
    pathRun tape (running 12 m time) (trialSteps w) =
      endOfTrial w (2*w+32) scan (time + (14*w+7)) := by
  dsimp only
  let ready := trialSetupMemory m
  let scan := sampleLoopMemory ready (w+32) (2*w+32) (fun i ↦ tape (5+i)) w
  have hp0 : ready 0 = (w+32 : ℕ) := by simp [ready, trialSetupMemory, h4]
  have hp1 : ready 1 = (2*w+32 : ℕ) := by simp [ready, trialSetupMemory, h5]
  have hp2 : ready 2 = (w : ℤ) := by simp [ready, trialSetupMemory, h2]
  have hp3 : ready 3 = 0 := by simp [ready, trialSetupMemory]
  have hc := sampleLoopMemory_control ready (w+32) (2*w+32) (fun i ↦ tape (5+i)) w
    (by omega) hp0 hp1 hp3
  have hs2 : scan 2 = w := hc.2.2.1.trans hp2
  have hs5 : scan 5 = (2*w+32 : ℕ) := by
    change sampleLoopMemory ready (w+32) (2*w+32) (fun i ↦ tape (5+i)) w 5 = _
    rw [hc.2.2.2.2.2]
    simp [ready, trialSetupMemory, h5]
  have hLim : scan 3 = scan 2 := hc.2.2.2.1.trans hs2.symm
  have hEnd : scan 1 = (2*w+32 + w : ℕ) := by
    simpa only [Nat.cast_add] using hc.2.1
  have hSetup : pathRun tape (running 12 m time) 5 = running 17 ready (time+5) :=
    pathRun_trial_setup tape m time
  have hScan : pathRun (fun i ↦ tape (5+i)) (running 17 ready (time+5)) (14*w) =
      running 17 scan (time+5+14*w) := by
    by_cases hw₀ : w = 0
    · subst w
      rfl
    · exact pathRun_sample_loop _ _ _ (w+32) (2*w+32) w w
        (by omega) (by omega) (by omega) le_rfl hp0 hp1 hp2 hp3
  have hTail (bits : ℕ → Fin 2) :
      pathRun bits (running (if scan 8 < 0 then 45 else 32) scan (time+5+14*w+1+1)) (5*w+9) =
        endOfTrial w (2*w+32) scan (time + (14*w+7)) := by
    have he : time + 5 + 14*w + 1 + 1 = time + (14*w+7) := by omega
    rw [he]
    by_cases h : scan 8 < 0
    · rw [if_pos h]
      simpa only [endOfTrial, if_pos h] using
        pathRun_output_eq bits scan (time + (14*w+7)) w (2*w+32)
          (by omega) (by omega) hs2 hs5 hEnd
    · rw [if_neg h]
      simpa only [endOfTrial, if_neg h] using
        pathRun_reject bits scan (time + (14*w+7)) w hs2
  rw [show trialSteps w = (((5+14*w)+1)+1)+(5*w+9) by unfold trialSteps; omega,
    pathRun_add _ _ (((5+14*w)+1)+1) (5*w+9), pathRun_add _ _ ((5+14*w)+1) 1,
    pathRun_add _ _ (5+14*w) 1, pathRun_add _ _ 5 (14*w), hSetup, hScan,
    pathRun_sample_exit _ _ _ hLim, pathRun_verdict_branch]
  exact hTail _

private theorem scanComparison_congr (x y : ℕ → ℤ) (b : ℕ → Fin 2) (w : ℕ)
    (h : ∀ i < w, x i = y i) : scanComparison x b w = scanComparison y b w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [scanComparison, scanComparison, h w (by omega), ih (fun i hi ↦ h i (by omega))]

private theorem trialSetupMemory_high (m : Memory) (i : ℕ) (hi : 10 ≤ i) :
    trialSetupMemory m i = m i := by
  unfold trialSetupMemory
  rw [Function.update_of_ne (show i ≠ 8 by omega),
    Function.update_of_ne (show i ≠ 6 by omega),
    Function.update_of_ne (show i ≠ 3 by omega),
    Function.update_of_ne (show i ≠ 1 by omega),
    Function.update_of_ne (show i ≠ 0 by omega)]

def integerInputDigit (m i : ℕ) : ℤ := ((inputBits m)[i]?.getD 0 : ℕ)

/-- The finite time and acceptance behaviour of one RN trial. -/
def TrialSemantics (m : ℕ) (tape : ℕ → Fin 2) (start : ℕ)
    (result : RandomIntRAM.State) : Prop :=
    let w := m.size
    let bits := trialOffsets tape
    result.time = start + trialSteps w ∧
      if scanComparison (integerInputDigit m) bits w < 0 then
        result.status = .done ∧
        (result.core.memory 0 = 1 ∧ result.core.memory 1 = 0 ∧
          result.core.memory 2 = scanLength bits w) ∧
        (∀ i < w, result.core.memory (3+i) = (bits i).val)
      else Ready m result

private theorem one_trial_end_semantics (m : ℕ) (tape : ℕ → Fin 2) (mem : Memory) (time : ℕ)
    (h2 : mem 2 = (m.size : ℤ))
    (h4 : mem 4 = (m.size+32 : ℕ)) (h5 : mem 5 = (2*m.size+32 : ℕ))
    (hmem : ∀ i < m.size, mem (m.size+32+i) = integerInputDigit m i) :
    let w := m.size
    let scan := sampleLoopMemory (trialSetupMemory mem) (w+32) (2*w+32)
      (fun i ↦ tape (5+i)) w
    TrialSemantics m tape time (endOfTrial w (2*w+32) scan (time+(14*w+7))) := by
  let w := m.size
  let a := w+32
  let c := 2*w+32
  let pre := trialSetupMemory mem
  let tape' := fun i ↦ tape (5+i)
  let scan := sampleLoopMemory pre a c tape' w
  have hpa : pre 0 = (a : ℤ) := by simp [pre, trialSetupMemory, h4, a, w]
  have hpc : pre 1 = (c : ℤ) := by simp [pre, trialSetupMemory, h5, c, w]
  have hp3 : pre 3 = 0 := by simp [pre, trialSetupMemory]
  have hp6 : pre 6 = 1 := by simp [pre, trialSetupMemory]
  have hp8 : pre 8 = 0 := by simp [pre, trialSetupMemory]
  have hp2 : pre 2 = w := by simp [pre, trialSetupMemory, h2, w]
  have hp4 : pre 4 = a := by simp [pre, trialSetupMemory, h4, a, w]
  have hp5 : pre 5 = c := by simp [pre, trialSetupMemory, h5, c, w]
  have hCt := sampleLoopMemory_control pre a c tape' w (by dsimp [c]; omega) hpa hpc hp3
  have hm2 : scan 2 = w := hCt.2.2.1.trans hp2
  have hm4 : scan 4 = a := hCt.2.2.2.2.1.trans hp4
  have hm5 : scan 5 = c := hCt.2.2.2.2.2.trans hp5
  have hm1 : scan 1 = (c+w : ℕ) := by simpa only [Nat.cast_add] using hCt.2.1
  have hSc := sampleLoopMemory_semantics pre a c w w tape'
    (by dsimp [a]; omega) (by dsimp [c]; omega) (by dsimp [a,c]; omega)
    le_rfl hpa hpc hp3 hp6 hp8
  have htape : (fun j ↦ tape' (14*j+1)) = trialOffsets tape := by
    funext i
    unfold tape' trialOffsets
    congr 1
    omega
  dsimp only at hSc
  rw [htape] at hSc
  have hStartDigits (i : ℕ) (hi : i < w) :
      pre (a+i) = integerInputDigit m i := by
    rw [show pre (a+i) = mem (a+i) from trialSetupMemory_high mem _ (by dsimp [a]; omega)]
    exact hmem i hi
  have hSign : scan 8 = scanComparison (integerInputDigit m) (trialOffsets tape) w :=
    hSc.2.1.trans (scanComparison_congr _ _ _ _ hStartDigits)
  have htime : time+(14*w+7)+(5*w+9) = time + trialSteps w := by
    unfold trialSteps
    omega
  unfold TrialSemantics
  dsimp only
  change
    (endOfTrial w c scan (time+(14*w+7))).time = time + trialSteps w ∧
      if scanComparison (integerInputDigit m) (trialOffsets tape) w < 0 then
        (endOfTrial w c scan (time+(14*w+7))).status = .done ∧
        ((endOfTrial w c scan (time+(14*w+7))).core.memory 0 = 1 ∧
          (endOfTrial w c scan (time+(14*w+7))).core.memory 1 = 0 ∧
          (endOfTrial w c scan (time+(14*w+7))).core.memory 2 = scanLength (trialOffsets tape) w) ∧
        (∀ i < w, (endOfTrial w c scan (time+(14*w+7))).core.memory (3+i) =
          (trialOffsets tape i).val)
      else Ready m (endOfTrial w c scan (time+(14*w+7)))
  rw [← hSign]
  by_cases h : scan 8 < 0
  · rw [if_pos h]
    have ho := pathRun_output tape scan (time+(14*w+7)) w c
      (by dsimp [c]; omega) (by dsimp [c]; omega) hm2 hm5 hm1
    dsimp only at ho
    rw [pathRun_output_eq _ _ _ _ _ (by dsimp [c]; omega) (by dsimp [c]; omega) hm2 hm5 hm1] at ho
    let out := finishOutput (copyMemory true (startOutput scan (c+w)) c 3 w) (c+w)
    have hEndState : endOfTrial w c scan (time + (14*w+7)) =
        ⟨⟨57,out⟩,.done,time+(14*w+7)+(5*w+9)⟩ := if_pos h
    rw [hEndState]
    refine ⟨htime, Eq.refl RandomIntRAM.Status.done, ⟨ho.2.2.1.1, ho.2.2.1.2.1, ?_⟩, ?_⟩
    · exact ho.2.2.1.2.2.trans hSc.1
    · intro i hi
      have hbit : tape' (14*i+1) = trialOffsets tape i := congrFun htape i
      exact (ho.2.2.2 i hi).trans (by simpa only [hbit] using hSc.2.2.1 i hi)
  · rw [if_neg h]
    have hEndState : endOfTrial w c scan (time + (14*w+7)) =
        running 12 (Function.update scan 3 (w : ℤ)) (time+(14*w+7)+(5*w+9)) := if_neg h
    rw [hEndState]
    refine ⟨htime, ⟨Eq.refl RandomIntRAM.Status.running, Eq.refl 12, ?_, ?_, ?_, ?_⟩⟩
    · change Function.update scan 3 (w : ℤ) 2 = (w : ℤ)
      rw [Function.update_of_ne (show (2 : ℕ) ≠ 3 by decide)]
      exact hm2
    · change Function.update scan 3 (w : ℤ) 4 = (a : ℤ)
      rw [Function.update_of_ne (show (4 : ℕ) ≠ 3 by decide)]
      exact hm4
    · change Function.update scan 3 (w : ℤ) 5 = (c : ℤ)
      rw [Function.update_of_ne (show (5 : ℕ) ≠ 3 by decide)]
      exact hm5
    · intro i hi
      change Function.update scan 3 (w : ℤ) (a+i) = _
      rw [Function.update_of_ne (show a+i ≠ 3 by dsimp [a]; omega)]
      exact (hSc.2.2.2 i hi).trans (hStartDigits i hi)

private theorem ready_state_eq (m : ℕ) (s : RandomIntRAM.State) (h : Ready m s) :
    s = running 12 s.core.memory s.time := by
  obtain ⟨⟨pc, mem⟩, status, time⟩ := s
  have hs : status = .running := h.1
  have hp : pc = 12 := h.2.1
  subst status
  subst pc
  rfl

/-- A ready state either halts with the sampled word or returns to the
start of the trial. The execution takes exactly `trialSteps m.size` instructions. -/
theorem one_trial_semantics (m : ℕ) (s : RandomIntRAM.State) (tape : ℕ → Fin 2)
    (hready : Ready m s) :
    TrialSemantics m tape s.time (pathRun tape s (trialSteps m.size)) := by
  have hs := ready_state_eq m s hready
  obtain ⟨_, _, h2, h4, h5, hmem⟩ := hready
  have hRunning := congrArg (fun state ↦ pathRun tape state (trialSteps m.size)) hs
  have hCore := pathRun_trial_core tape s.core.memory s.time m.size h2 h4 h5
  have hEnd := one_trial_end_semantics m tape s.core.memory s.time h2 h4 h5 hmem
  exact Eq.mpr (congrArg (TrialSemantics m tape s.time) (hRunning.trans hCore)) hEnd

private theorem sampleLoopMemory_tape_congr (m : Memory) (src dst k : ℕ)
    (x y : ℕ → Fin 2) (h : ∀ i < k, x (14*i+1) = y (14*i+1)) :
    sampleLoopMemory m src dst x k = sampleLoopMemory m src dst y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sampleLoopMemory, sampleLoopMemory, ih (fun i hi ↦ h i (by omega)), h k (by omega)]

/-- Embed the sampled bits at their instruction offsets. Time slots occupied
by deterministic instructions are filled with zero. -/
def tapeFor {w : ℕ} (b : Fin w → Fin 2) (j : ℕ) : Fin 2 :=
  let i := (j-6)/14
  if h : i < w then b ⟨i,h⟩ else 0

theorem trialOffsets_tapeFor {w : ℕ} (b : Fin w → Fin 2) (i : Fin w) :
    trialOffsets (tapeFor b) i.val = b i := by
  have he : (14*i.val+6-6)/14 = i.val := by omega
  simp [tapeFor, trialOffsets, he, i.isLt]

/-- Final state of one fixed-length trial given only its genuinely random
positions. Any full instruction tape with these bit values has this state. -/
def finish (m : ℕ) (s : RandomIntRAM.State) (b : Fin m.size → Fin 2) :
    RandomIntRAM.State :=
  pathRun (tapeFor b) s (trialSteps m.size)

theorem pathRun_trial_finish (m : ℕ) (s : RandomIntRAM.State) (tape : ℕ → Fin 2)
    (hReady : Ready m s) :
    pathRun tape s (trialSteps m.size) = finish m s (fun i ↦ trialOffsets tape i.val) := by
  obtain ⟨⟨pc,mem⟩,st,time⟩ := s
  obtain ⟨hs,hpc,h2,h4,h5,hmem⟩ := hReady
  change st = .running at hs
  change pc = 12 at hpc
  subst st
  subst pc
  rw [show ({ core := { pc := 12, memory := mem }, status := .running, time := time } :
        RandomIntRAM.State) = running 12 mem time from rfl]
  unfold finish
  rw [pathRun_trial_core _ _ _ _ h2 h4 h5, pathRun_trial_core _ _ _ _ h2 h4 h5]
  congr 1
  apply sampleLoopMemory_tape_congr
  intro i hi
  have eq := trialOffsets_tapeFor (fun (j : Fin m.size) ↦ trialOffsets tape j.val) ⟨i,hi⟩
  simpa only [trialOffsets, show 5+(14*i+1)=14*i+6 by omega] using eq.symm

/-- A bound for the store after an individual instruction. -/
private def rnAllowance (n t : ℕ) : ℤ := ((n : ℤ) + 40) * (t + 1)
private def rnBounds (k : ℤ) (mem : Memory) : Prop := ∀ j, -k ≤ mem j ∧ mem j ≤ k
private def rnBits (base : ℕ) (mem : Memory) : Prop :=
  ∀ j, base ≤ j → 0 ≤ mem j ∧ mem j ≤ 1

private theorem rnAllowance_step (n t : ℕ) :
    rnAllowance n (t+1) = rnAllowance n t + (n : ℤ) + 40 := by
  simp [rnAllowance]
  ring

private theorem rnBounds_mono {B B' : ℤ} {mem : Memory} (h : rnBounds B mem) (hle : B ≤ B') :
    rnBounds B' mem := by intro i; have := h i; omega

private theorem rnBounds_write {B : ℤ} {mem : Memory} (h : rnBounds B mem)
    (dst : ℕ) (v : ℤ) (hv : -B ≤ v ∧ v ≤ B) : rnBounds B (Function.update mem dst v) := by
  intro j
  by_cases hj : j = dst
  · simpa [hj] using hv
  · simpa [Function.update_of_ne hj] using h j

private theorem rnBits_mono {a b : ℕ} {mem : Memory} (h : rnBits a mem) (hle : a ≤ b) :
    rnBits b mem := fun j hj ↦ h j (hle.trans hj)

private theorem rnBits_write {a : ℕ} {mem : Memory} (h : rnBits a mem)
    (i : ℕ) (z : ℤ) (hz : i < a ∨ (0 ≤ z ∧ z ≤ 1)) : rnBits a (Function.update mem i z) := by
  intro j hj
  by_cases e : j = i
  · subst j
    simp only [Function.update_self]
    rcases hz with hlt | hz
    · omega
    · exact hz
  · simpa [Function.update_of_ne e] using h j hj

private def rnControl (n pc : ℕ) (m : Memory) : Prop :=
  match pc with
  | 0 => rnBits 3 m ∧ m 2 = (n : ℤ)
  | 1 => rnBits 3 m ∧ m 2 = (n : ℤ) ∧ 3 ≤ m 0
  | 2 => rnBits 3 m ∧ m 2 = (n : ℤ) ∧ 3 ≤ m 0 ∧ 10 ≤ m 1
  | 3 | 4 | 5 | 6 | 7 | 8 => rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1
  | 9 => rnBits 10 m ∧ m 2 = (n : ℤ)
  | 10 => rnBits 10 m ∧ m 2 = (n : ℤ) ∧ 10 ≤ m 4
  | 11 | 12 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 => rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
  | 13 => rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
  | 14 => rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
  | 15 => rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3
  | 16 | 17 | 18 | 19 | 20 | 23 | 28 | 29 | 30 | 31 => rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6
  | 21 => rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ m 9 = m 3 - m 6
  | 22 => rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ (m 9 = 0 ∨ m 9 = m 3 - m 6)
  | 24 | 27 => rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ (-1 ≤ m 7 ∧ m 7 ≤ 1)
  | 25 | 26 => rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ (-1 ≤ m 7 ∧ m 7 ≤ 1) ∧ (0 ≤ m 9 ∧ m 9 ≤ 1)
  | 45 => rnBits 10 m ∧ 10 ≤ m 1 ∧ 10 ≤ m 5
  | 46 => 10 ≤ m 5
  | 47 => 3 ≤ m 0 ∧ 10 ≤ m 5
  | 48 => 3 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 5
  | 49 | 50 | 51 | 52 | 53 | 54 => 3 ≤ m 0 ∧ 10 ≤ m 1
  | _ => True

private def rnSafe (n : ℕ) (s : RandomIntRAM.State) : Prop :=
  rnBounds (rnAllowance n s.time) s.core.memory ∧
  (s.status = .running → rnControl n s.core.pc s.core.memory)

private def rnPcSafe (pc : ℕ) : Prop :=
  ∀ (n t : ℕ) (m : Memory) (bit : Fin 2),
    rnBounds (rnAllowance n t) m → rnControl n pc m →
    rnSafe n (pathStep bit ⟨⟨pc,m⟩,.running,t⟩)

private theorem rnPcSafe_0 : rnPcSafe 0 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) at hc
  obtain ⟨hbits, hwidth⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 0 (3 : ℤ)
  have hs : pathStep bit ⟨⟨0,m⟩,.running,t⟩ = ⟨⟨1,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change rnBits 3 mem ∧ mem 2 = (n : ℤ) ∧ 3 ≤ mem 0
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 0)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_1 : rnPcSafe 1 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) ∧ 3 ≤ m 0 at hc
  obtain ⟨hbits, hwidth, hptr0⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 1 (m 2 + 32 : ℤ)
  have hs : pathStep bit ⟨⟨1,m⟩,.running,t⟩ = ⟨⟨2,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 2
    omega
  · intro _
    change rnBits 3 mem ∧ mem 2 = (n : ℤ) ∧ 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_2 : rnPcSafe 2 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) ∧ 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hbits, hwidth, hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 2 (m 2 + 3 : ℤ)
  have hs : pathStep bit ⟨⟨2,m⟩,.running,t⟩ = ⟨⟨3,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 2
    omega
  · intro _
    change rnBits 3 mem ∧ mem 2 = (n : ℤ) + 3 ∧ 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
      all_goals first | assumption | omega

private theorem rnPcSafe_3 : rnPcSafe 3 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hbits, hwidth, hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  by_cases condition : m 0 = m 2
  ·
    have hs : pathStep bit ⟨⟨3,m⟩,.running,t⟩ = ⟨⟨8,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1
    refine ⟨?_ , ?_ , ?_ , ?_⟩
    ·
      exact hbits
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega
  ·
    have hs : pathStep bit ⟨⟨3,m⟩,.running,t⟩ = ⟨⟨4,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1
    refine ⟨?_ , ?_ , ?_ , ?_⟩
    ·
      exact hbits
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega

private theorem rnPcSafe_4 : rnPcSafe 4 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hbits, hwidth, hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hp0 : 0 ≤ m 0 := by omega
  have hp1 : 0 ≤ m 1 := by omega
  have hd0 := hbits (m 0).toNat (by omega)
  let mem := Function.update m ((m 1).toNat) (m (m 0).toNat : ℤ)
  have hs : pathStep bit ⟨⟨4,m⟩,.running,t⟩ = ⟨⟨5,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem, hp0, hp1]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb (m 0).toNat
    omega
  · intro _
    change rnBits 3 mem ∧ mem 2 = (n : ℤ) + 3 ∧ 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      right; exact hd0
    ·
      simp only [mem, Function.update_of_ne (show 2 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_of_ne (show 0 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_of_ne (show 1 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega

private theorem rnPcSafe_5 : rnPcSafe 5 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hbits, hwidth, hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 0 (m 0 + 1 : ℤ)
  have hs : pathStep bit ⟨⟨5,m⟩,.running,t⟩ = ⟨⟨6,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 0
    omega
  · intro _
    change rnBits 3 mem ∧ mem 2 = (n : ℤ) + 3 ∧ 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 0)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
      all_goals first | assumption | omega

private theorem rnPcSafe_6 : rnPcSafe 6 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hbits, hwidth, hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 1 (m 1 + 1 : ℤ)
  have hs : pathStep bit ⟨⟨6,m⟩,.running,t⟩ = ⟨⟨7,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 1
    omega
  · intro _
    change rnBits 3 mem ∧ mem 2 = (n : ℤ) + 3 ∧ 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_7 : rnPcSafe 7 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hbits, hwidth, hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hs : pathStep bit ⟨⟨7,m⟩,.running,t⟩ = ⟨⟨3,m⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison]
  rw [hs]
  refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
  change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1
  refine ⟨?_ , ?_ , ?_ , ?_⟩
  ·
    exact hbits
  ·
    first | assumption | omega
  ·
    first | assumption | omega
  ·
    first | assumption | omega

private theorem rnPcSafe_8 : rnPcSafe 8 := by
  intro n t m bit hb hc
  change rnBits 3 m ∧ m 2 = (n : ℤ) + 3 ∧ 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hbits, hwidth, hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 2 (m 2 + (-3) : ℤ)
  have hs : pathStep bit ⟨⟨8,m⟩,.running,t⟩ = ⟨⟨9,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 2
    omega
  · intro _
    change rnBits 10 mem ∧ mem 2 = (n : ℤ)
    refine ⟨?_ , ?_⟩
    ·
      apply rnBits_write (rnBits_mono hbits (by decide : 3 ≤ 10))
      left; decide
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_9 : rnPcSafe 9 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ m 2 = (n : ℤ) at hc
  obtain ⟨hbits, hwidth⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 4 (m 2 + 32 : ℤ)
  have hs : pathStep bit ⟨⟨9,m⟩,.running,t⟩ = ⟨⟨10,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 2
    omega
  · intro _
    change rnBits 10 mem ∧ mem 2 = (n : ℤ) ∧ 10 ≤ mem 4
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 4)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_10 : rnPcSafe 10 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ m 2 = (n : ℤ) ∧ 10 ≤ m 4 at hc
  obtain ⟨hbits, hwidth, hbase4⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 5 (m 4 + m 2 : ℤ)
  have hs : pathStep bit ⟨⟨10,m⟩,.running,t⟩ = ⟨⟨11,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 4
    have := hb 2
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 5)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_11 : rnPcSafe 11 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hs : pathStep bit ⟨⟨11,m⟩,.running,t⟩ = ⟨⟨12,m⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison]
  rw [hs]
  refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
  refine ⟨?_ , ?_ , ?_⟩
  ·
    exact hbits
  ·
    first | assumption | omega
  ·
    first | assumption | omega

private theorem rnPcSafe_12 : rnPcSafe 12 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 0 (m 4 : ℤ)
  have hs : pathStep bit ⟨⟨12,m⟩,.running,t⟩ = ⟨⟨13,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 4
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 0)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 0)]
      all_goals first | assumption | omega

private theorem rnPcSafe_13 : rnPcSafe 13 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hptr0, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 1 (m 5 : ℤ)
  have hs : pathStep bit ⟨⟨13,m⟩,.running,t⟩ = ⟨⟨14,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 5
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 1)]
      all_goals first | assumption | omega

private theorem rnPcSafe_14 : rnPcSafe 14 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (0 : ℤ)
  have hs : pathStep bit ⟨⟨14,m⟩,.running,t⟩ = ⟨⟨15,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_15 : rnPcSafe 15 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 6 (1 : ℤ)
  have hs : pathStep bit ⟨⟨15,m⟩,.running,t⟩ = ⟨⟨16,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_16 : rnPcSafe 16 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 8 (0 : ℤ)
  have hs : pathStep bit ⟨⟨16,m⟩,.running,t⟩ = ⟨⟨17,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 8)]
      all_goals first | assumption | omega

private theorem rnPcSafe_17 : rnPcSafe 17 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  by_cases condition : m 3 = m 2
  ·
    have hs : pathStep bit ⟨⟨17,m⟩,.running,t⟩ = ⟨⟨31,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      exact hbits
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega
  ·
    have hs : pathStep bit ⟨⟨17,m⟩,.running,t⟩ = ⟨⟨18,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      exact hbits
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega
    ·
      first | assumption | omega

private theorem rnPcSafe_18 : rnPcSafe 18 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hp1 : 0 ≤ m 1 := by omega
  have hbit : (bit.val : ℤ) = 0 ∨ (bit.val : ℤ) = 1 := by have := bit.isLt; omega
  let mem := Function.update m ((m 1).toNat) ((bit.val : ℤ) : ℤ)
  have hs : pathStep bit ⟨⟨18,m⟩,.running,t⟩ = ⟨⟨19,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem, hp1]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      right; omega
    ·
      simp only [mem, Function.update_of_ne (show 0 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_of_ne (show 1 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_of_ne (show 4 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_of_ne (show 5 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_of_ne (show 3 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_of_ne (show 6 ≠ (m 1).toNat by omega)]
      all_goals first | assumption | omega

private theorem rnPcSafe_19 : rnPcSafe 19 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 + 1 : ℤ)
  have hs : pathStep bit ⟨⟨19,m⟩,.running,t⟩ = ⟨⟨20,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_20 : rnPcSafe 20 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 9 (m 3 - m 6 : ℤ)
  have hs : pathStep bit ⟨⟨20,m⟩,.running,t⟩ = ⟨⟨21,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    have := hb 6
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6 ∧ mem 9 = mem 3 - mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), Function.update_of_ne (by decide : (6 : ℕ) ≠ 9)]
      all_goals first | assumption | omega

private theorem rnPcSafe_21 : rnPcSafe 21 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ m 9 = m 3 - m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6, hdelta⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hp1 : 0 ≤ m 1 := by omega
  have hd1 := hbits (m 1).toNat (by omega)
  have hbit : m (m 1).toNat = 0 ∨ m (m 1).toNat = 1 := by omega
  let mem := Function.update m 9 (m 9 * m (m 1).toNat : ℤ)
  have hs : pathStep bit ⟨⟨21,m⟩,.running,t⟩ = ⟨⟨22,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem, hp1]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 9
    have := hb (m 1).toNat
    rcases hbit with h | h <;> rw [h] <;> simp <;> omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6 ∧ (mem 9 = 0 ∨ mem 9 = mem 3 - mem 6)
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9), Function.update_of_ne (by decide : (6 : ℕ) ≠ 9)]
      rcases hbit with h | h <;> rw [h] <;> simp <;> omega

private theorem rnPcSafe_22 : rnPcSafe 22 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ (m 9 = 0 ∨ m 9 = m 3 - m 6) at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6, hscaled⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 6 (m 6 + m 9 : ℤ)
  have hs : pathStep bit ⟨⟨22,m⟩,.running,t⟩ = ⟨⟨23,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 6
    have := hb 9
    have := hb 3
    rcases hscaled with h | h <;> rw [h] <;> omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 6)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      rcases hscaled with h | h <;> rw [h] <;> omega

private theorem rnPcSafe_23 : rnPcSafe 23 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hp0 : 0 ≤ m 0 := by omega
  have hp1 : 0 ≤ m 1 := by omega
  have hd0 := hbits (m 0).toNat (by omega)
  have hd1 := hbits (m 1).toNat (by omega)
  let mem := Function.update m 7 (m (m 1).toNat - m (m 0).toNat : ℤ)
  have hs : pathStep bit ⟨⟨23,m⟩,.running,t⟩ = ⟨⟨24,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem, hp0, hp1]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb (m 1).toNat
    have := hb (m 0).toNat
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6 ∧ (-1 ≤ mem 7 ∧ mem 7 ≤ 1)
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 7)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 7)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 7)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 7)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 7)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_24 : rnPcSafe 24 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ (-1 ≤ m 7 ∧ m 7 ≤ 1) at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6, hdiff⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hbit : m 7 = -1 ∨ m 7 = 0 ∨ m 7 = 1 := by omega
  let mem := Function.update m 9 (m 7 * m 7 : ℤ)
  have hs : pathStep bit ⟨⟨24,m⟩,.running,t⟩ = ⟨⟨25,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 7
    rcases hbit with h | h | h <;> rw [h] <;> simp <;> omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6 ∧ (-1 ≤ mem 7 ∧ mem 7 ≤ 1) ∧ (0 ≤ mem 9 ∧ mem 9 ≤ 1)
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (7 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      rcases hbit with h | h | h <;> rw [h] <;> simp <;> omega

private theorem rnPcSafe_25 : rnPcSafe 25 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ (-1 ≤ m 7 ∧ m 7 ≤ 1) ∧ (0 ≤ m 9 ∧ m 9 ≤ 1) at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6, hdiff, hmask⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 9 (1 - m 9 : ℤ)
  have hs : pathStep bit ⟨⟨25,m⟩,.running,t⟩ = ⟨⟨26,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 9
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6 ∧ (-1 ≤ mem 7 ∧ mem 7 ≤ 1) ∧ (0 ≤ mem 9 ∧ mem 9 ≤ 1)
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (7 : ℕ) ≠ 9)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_26 : rnPcSafe 26 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ (-1 ≤ m 7 ∧ m 7 ≤ 1) ∧ (0 ≤ m 9 ∧ m 9 ≤ 1) at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6, hdiff, hmask⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hbit : m 9 = 0 ∨ m 9 = 1 := by omega
  let mem := Function.update m 8 (m 8 * m 9 : ℤ)
  have hs : pathStep bit ⟨⟨26,m⟩,.running,t⟩ = ⟨⟨27,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 8
    have := hb 9
    rcases hbit with h | h <;> rw [h] <;> simp <;> omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6 ∧ (-1 ≤ mem 7 ∧ mem 7 ≤ 1)
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (7 : ℕ) ≠ 8)]
      all_goals first | assumption | omega

private theorem rnPcSafe_27 : rnPcSafe 27 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 ∧ (-1 ≤ m 7 ∧ m 7 ≤ 1) at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6, hdiff⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 8 (m 8 + m 7 : ℤ)
  have hs : pathStep bit ⟨⟨27,m⟩,.running,t⟩ = ⟨⟨28,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 8
    have := hb 7
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 8)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 8)]
      all_goals first | assumption | omega

private theorem rnPcSafe_28 : rnPcSafe 28 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 0 (m 0 + 1 : ℤ)
  have hs : pathStep bit ⟨⟨28,m⟩,.running,t⟩ = ⟨⟨29,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 0
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 0)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 0)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 0)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 0)]
      all_goals first | assumption | omega

private theorem rnPcSafe_29 : rnPcSafe 29 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 1 (m 1 + 1 : ℤ)
  have hs : pathStep bit ⟨⟨29,m⟩,.running,t⟩ = ⟨⟨30,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 1
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5 ∧ 0 ≤ mem 3 ∧ 0 ≤ mem 6
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 1)]
      all_goals first | assumption | omega

private theorem rnPcSafe_30 : rnPcSafe 30 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hs : pathStep bit ⟨⟨30,m⟩,.running,t⟩ = ⟨⟨17,m⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison]
  rw [hs]
  refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
  ·
    exact hbits
  ·
    first | assumption | omega
  ·
    first | assumption | omega
  ·
    first | assumption | omega
  ·
    first | assumption | omega
  ·
    first | assumption | omega
  ·
    first | assumption | omega

private theorem rnPcSafe_31 : rnPcSafe 31 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 ∧ 0 ≤ m 3 ∧ 0 ≤ m 6 at hc
  obtain ⟨hbits, hptr0, hptr1, hbase4, hbase5, hcount3, hlength6⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  by_cases condition : m 8 < 0
  ·
    have hs : pathStep bit ⟨⟨31,m⟩,.running,t⟩ = ⟨⟨45,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change rnBits 10 m ∧ 10 ≤ m 1 ∧ 10 ≤ m 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      exact hbits
    ·
      first | assumption | omega
    ·
      first | assumption | omega
  ·
    have hs : pathStep bit ⟨⟨31,m⟩,.running,t⟩ = ⟨⟨32,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      exact hbits
    ·
      first | assumption | omega
    ·
      first | assumption | omega

private theorem rnPcSafe_32 : rnPcSafe 32 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (0 : ℤ)
  have hs : pathStep bit ⟨⟨32,m⟩,.running,t⟩ = ⟨⟨33,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_33 : rnPcSafe 33 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  by_cases condition : m 3 = m 2
  ·
    have hs : pathStep bit ⟨⟨33,m⟩,.running,t⟩ = ⟨⟨38,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      exact hbits
    ·
      first | assumption | omega
    ·
      first | assumption | omega
  ·
    have hs : pathStep bit ⟨⟨33,m⟩,.running,t⟩ = ⟨⟨34,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      exact hbits
    ·
      first | assumption | omega
    ·
      first | assumption | omega

private theorem rnPcSafe_34 : rnPcSafe 34 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 + 1 : ℤ)
  have hs : pathStep bit ⟨⟨34,m⟩,.running,t⟩ = ⟨⟨35,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_35 : rnPcSafe 35 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 : ℤ)
  have hs : pathStep bit ⟨⟨35,m⟩,.running,t⟩ = ⟨⟨36,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_36 : rnPcSafe 36 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 : ℤ)
  have hs : pathStep bit ⟨⟨36,m⟩,.running,t⟩ = ⟨⟨37,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_37 : rnPcSafe 37 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hs : pathStep bit ⟨⟨37,m⟩,.running,t⟩ = ⟨⟨33,m⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison]
  rw [hs]
  refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
  refine ⟨?_ , ?_ , ?_⟩
  ·
    exact hbits
  ·
    first | assumption | omega
  ·
    first | assumption | omega

private theorem rnPcSafe_38 : rnPcSafe 38 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 : ℤ)
  have hs : pathStep bit ⟨⟨38,m⟩,.running,t⟩ = ⟨⟨39,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_39 : rnPcSafe 39 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 : ℤ)
  have hs : pathStep bit ⟨⟨39,m⟩,.running,t⟩ = ⟨⟨40,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_40 : rnPcSafe 40 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 : ℤ)
  have hs : pathStep bit ⟨⟨40,m⟩,.running,t⟩ = ⟨⟨41,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_41 : rnPcSafe 41 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 : ℤ)
  have hs : pathStep bit ⟨⟨41,m⟩,.running,t⟩ = ⟨⟨42,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_42 : rnPcSafe 42 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 : ℤ)
  have hs : pathStep bit ⟨⟨42,m⟩,.running,t⟩ = ⟨⟨43,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_43 : rnPcSafe 43 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 3 (m 3 : ℤ)
  have hs : pathStep bit ⟨⟨43,m⟩,.running,t⟩ = ⟨⟨44,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 3
    omega
  · intro _
    change rnBits 10 mem ∧ 10 ≤ mem 4 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      apply rnBits_write hbits
      left; decide
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
      all_goals first | assumption | omega

private theorem rnPcSafe_44 : rnPcSafe 44 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hbase4, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hs : pathStep bit ⟨⟨44,m⟩,.running,t⟩ = ⟨⟨12,m⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison]
  rw [hs]
  refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
  change rnBits 10 m ∧ 10 ≤ m 4 ∧ 10 ≤ m 5
  refine ⟨?_ , ?_ , ?_⟩
  ·
    exact hbits
  ·
    first | assumption | omega
  ·
    first | assumption | omega

private theorem rnPcSafe_45 : rnPcSafe 45 := by
  intro n t m bit hb hc
  change rnBits 10 m ∧ 10 ≤ m 1 ∧ 10 ≤ m 5 at hc
  obtain ⟨hbits, hptr1, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hp1 : 0 ≤ m 1 := by omega
  let mem := Function.update m ((m 1).toNat) (m 6 : ℤ)
  have hs : pathStep bit ⟨⟨45,m⟩,.running,t⟩ = ⟨⟨46,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem, hp1]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 6
    omega
  · intro _
    change 10 ≤ mem 5
    simp only [mem, Function.update_of_ne (show 5 ≠ (m 1).toNat by omega)]
    all_goals first | assumption | omega

private theorem rnPcSafe_46 : rnPcSafe 46 := by
  intro n t m bit hb hc
  have hbase5 : 10 ≤ m 5 := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 0 (3 : ℤ)
  have hs : pathStep bit ⟨⟨46,m⟩,.running,t⟩ = ⟨⟨47,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change 3 ≤ mem 0 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_⟩
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 0)]
      all_goals first | assumption | omega

private theorem rnPcSafe_47 : rnPcSafe 47 := by
  intro n t m bit hb hc
  change 3 ≤ m 0 ∧ 10 ≤ m 5 at hc
  obtain ⟨hptr0, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 1 (m 5 : ℤ)
  have hs : pathStep bit ⟨⟨47,m⟩,.running,t⟩ = ⟨⟨48,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 5
    omega
  · intro _
    change 3 ≤ mem 0 ∧ 10 ≤ mem 1 ∧ 10 ≤ mem 5
    refine ⟨?_ , ?_ , ?_⟩
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 1)]
      all_goals first | assumption | omega

private theorem rnPcSafe_48 : rnPcSafe 48 := by
  intro n t m bit hb hc
  change 3 ≤ m 0 ∧ 10 ≤ m 1 ∧ 10 ≤ m 5 at hc
  obtain ⟨hptr0, hptr1, hbase5⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 2 (m 2 + 3 : ℤ)
  have hs : pathStep bit ⟨⟨48,m⟩,.running,t⟩ = ⟨⟨49,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 2
    omega
  · intro _
    change 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_⟩
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
      all_goals first | assumption | omega

private theorem rnPcSafe_49 : rnPcSafe 49 := by
  intro n t m bit hb hc
  change 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  by_cases condition : m 0 = m 2
  ·
    have hs : pathStep bit ⟨⟨49,m⟩,.running,t⟩ = ⟨⟨54,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change 3 ≤ m 0 ∧ 10 ≤ m 1
    refine ⟨?_ , ?_⟩
    ·
      first | assumption | omega
    ·
      first | assumption | omega
  ·
    have hs : pathStep bit ⟨⟨49,m⟩,.running,t⟩ = ⟨⟨50,m⟩,.running,t+1⟩ := by
      simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, condition]
    rw [hs]
    refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
    change 3 ≤ m 0 ∧ 10 ≤ m 1
    refine ⟨?_ , ?_⟩
    ·
      first | assumption | omega
    ·
      first | assumption | omega

private theorem rnPcSafe_50 : rnPcSafe 50 := by
  intro n t m bit hb hc
  change 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hp0 : 0 ≤ m 0 := by omega
  have hp1 : 0 ≤ m 1 := by omega
  let mem := Function.update m ((m 0).toNat) (m (m 1).toNat : ℤ)
  have hs : pathStep bit ⟨⟨50,m⟩,.running,t⟩ = ⟨⟨51,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem, hp0, hp1]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb (m 1).toNat
    omega
  · intro _
    change 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_⟩
    ·
      simp only [mem, Function.update_of_ne (show 0 ≠ (m 0).toNat by omega)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_of_ne (show 1 ≠ (m 0).toNat by omega)]
      all_goals first | assumption | omega

private theorem rnPcSafe_51 : rnPcSafe 51 := by
  intro n t m bit hb hc
  change 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 0 (m 0 + 1 : ℤ)
  have hs : pathStep bit ⟨⟨51,m⟩,.running,t⟩ = ⟨⟨52,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 0
    omega
  · intro _
    change 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_⟩
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
      all_goals first | assumption | omega

private theorem rnPcSafe_52 : rnPcSafe 52 := by
  intro n t m bit hb hc
  change 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 1 (m 1 + 1 : ℤ)
  have hs : pathStep bit ⟨⟨52,m⟩,.running,t⟩ = ⟨⟨53,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb 1
    omega
  · intro _
    change 3 ≤ mem 0 ∧ 10 ≤ mem 1
    refine ⟨?_ , ?_⟩
    ·
      simp only [mem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      all_goals first | assumption | omega
    ·
      simp only [mem, Function.update_self]
      all_goals first | assumption | omega

private theorem rnPcSafe_53 : rnPcSafe 53 := by
  intro n t m bit hb hc
  change 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hs : pathStep bit ⟨⟨53,m⟩,.running,t⟩ = ⟨⟨49,m⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison]
  rw [hs]
  refine ⟨rnBounds_mono hb hmono, fun _ ↦ ?_⟩
  change 3 ≤ m 0 ∧ 10 ≤ m 1
  refine ⟨?_ , ?_⟩
  ·
    first | assumption | omega
  ·
    first | assumption | omega

private theorem rnPcSafe_54 : rnPcSafe 54 := by
  intro n t m bit hb hc
  change 3 ≤ m 0 ∧ 10 ≤ m 1 at hc
  obtain ⟨hptr0, hptr1⟩ := hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hp1 : 0 ≤ m 1 := by omega
  let mem := Function.update m 2 (m (m 1).toNat : ℤ)
  have hs : pathStep bit ⟨⟨54,m⟩,.running,t⟩ = ⟨⟨55,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem, hp1]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    have := hb (m 1).toNat
    omega
  · intro _
    change True
    trivial

private theorem rnPcSafe_55 : rnPcSafe 55 := by
  intro n t m bit hb hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 0 (1 : ℤ)
  have hs : pathStep bit ⟨⟨55,m⟩,.running,t⟩ = ⟨⟨56,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change True
    trivial

private theorem rnPcSafe_56 : rnPcSafe 56 := by
  intro n t m bit hb hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  let mem := Function.update m 1 (0 : ℤ)
  have hs : pathStep bit ⟨⟨56,m⟩,.running,t⟩ = ⟨⟨57,mem⟩,.running,t+1⟩ := by
    simp [pathStep, program, store, write, update, incr, branch, jump, idle, RandomIntRAM.deterministicCode, IntRAM.step, IntRAM.read, IntRAM.address, IntRAM.arithmetic, IntRAM.comparison, mem]
  rw [hs]
  constructor
  · apply rnBounds_write (rnBounds_mono hb hmono)
    rw [rnAllowance_step]
    omega
  · intro _
    change True
    trivial

private theorem rnPcSafe_57 : rnPcSafe 57 := by
  intro n t m bit hb hc
  have hn : 0 ≤ (n : ℤ) := by positivity
  have hscale : 0 ≤ rnAllowance n t := by unfold rnAllowance; positivity
  have hmono : rnAllowance n t ≤ rnAllowance n (t+1) := by rw [rnAllowance_step]; omega
  have hs : pathStep bit ⟨⟨57,m⟩,.running,t⟩ = ⟨⟨57,m⟩,.done,t+1⟩ := by rfl
  rw [hs]
  exact ⟨rnBounds_mono hb hmono, by simp⟩


private theorem rnSafe_pathStep (n : ℕ) (s : RandomIntRAM.State) (b : Fin 2)
    (h : rnSafe n s) : rnSafe n (pathStep b s) := by
  rcases s with ⟨⟨pc, m⟩, status, t⟩
  cases status with
  | done => simpa only [pathStep, ne_eq, reduceCtorEq, not_false_eq_true, if_true] using h
  | fault => simpa only [pathStep, ne_eq, reduceCtorEq, not_false_eq_true, if_true] using h
  | running =>
    by_cases hp : pc < 58
    · have hs : rnPcSafe pc := by
        interval_cases pc <;> first
          | exact rnPcSafe_0
          | exact rnPcSafe_1
          | exact rnPcSafe_2
          | exact rnPcSafe_3
          | exact rnPcSafe_4
          | exact rnPcSafe_5
          | exact rnPcSafe_6
          | exact rnPcSafe_7
          | exact rnPcSafe_8
          | exact rnPcSafe_9
          | exact rnPcSafe_10
          | exact rnPcSafe_11
          | exact rnPcSafe_12
          | exact rnPcSafe_13
          | exact rnPcSafe_14
          | exact rnPcSafe_15
          | exact rnPcSafe_16
          | exact rnPcSafe_17
          | exact rnPcSafe_18
          | exact rnPcSafe_19
          | exact rnPcSafe_20
          | exact rnPcSafe_21
          | exact rnPcSafe_22
          | exact rnPcSafe_23
          | exact rnPcSafe_24
          | exact rnPcSafe_25
          | exact rnPcSafe_26
          | exact rnPcSafe_27
          | exact rnPcSafe_28
          | exact rnPcSafe_29
          | exact rnPcSafe_30
          | exact rnPcSafe_31
          | exact rnPcSafe_32
          | exact rnPcSafe_33
          | exact rnPcSafe_34
          | exact rnPcSafe_35
          | exact rnPcSafe_36
          | exact rnPcSafe_37
          | exact rnPcSafe_38
          | exact rnPcSafe_39
          | exact rnPcSafe_40
          | exact rnPcSafe_41
          | exact rnPcSafe_42
          | exact rnPcSafe_43
          | exact rnPcSafe_44
          | exact rnPcSafe_45
          | exact rnPcSafe_46
          | exact rnPcSafe_47
          | exact rnPcSafe_48
          | exact rnPcSafe_49
          | exact rnPcSafe_50
          | exact rnPcSafe_51
          | exact rnPcSafe_52
          | exact rnPcSafe_53
          | exact rnPcSafe_54
          | exact rnPcSafe_55
          | exact rnPcSafe_56
          | exact rnPcSafe_57
      exact hs n t m b h.1 (h.2 rfl)
    · have hpc : program.length ≤ pc := by change 58 ≤ pc; omega
      have he : program.getD pc (.deterministic .halt) = .deterministic .halt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hpc]
      have hs : pathStep b ⟨⟨pc,m⟩,.running,t⟩ = ⟨⟨pc,m⟩,.done,t+1⟩ := by
        simp [pathStep, List.getElem?_eq_none hpc]
      rw [hs]
      refine ⟨rnBounds_mono h.1 ?_, by simp⟩
      change rnAllowance n t ≤ rnAllowance n (t+1)
      rw [rnAllowance_step]
      have : 0 ≤ (n : ℤ) := by positivity
      omega

/-- Every cell of every reachable RN state is polynomially bounded. At the comparison
instructions the two operands are bits, so squaring their difference yields zero or one. -/
theorem program_storeBound (m : ℕ) (hm : 0 < m) :
    RandomIntRAM.StoreBound program RandomIntRAM.noOracles [(m : ℤ)] 41 2 := by
  let width := (IntRAM.binaryDigits m).length
  let inp : List ℤ := [(m : ℤ)]
  have hser : IntRAM.serialize inp =
      [1,0,(width : ℤ)] ++ (IntRAM.binaryDigits m).map Int.ofNat := by
    simp [inp, IntRAM.serialize, IntRAM.serializeInteger, width]
  have hlen : (IntRAM.serialize inp).length = width + 3 := by rw [hser]; simp [width]
  have hwidth : IntRAM.inputMemory inp 2 = width := by simp [IntRAM.inputMemory, hser]
  have hbits : rnBits 3 (IntRAM.inputMemory inp) := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [IntRAM.inputMemory,hser]
    rw [Nat.add_comm 3 k]
    change 0 ≤ ((IntRAM.binaryDigits m).map Int.ofNat).getD k 0 ∧
      ((IntRAM.binaryDigits m).map Int.ofNat).getD k 0 ≤ 1
    by_cases hk : k < ((IntRAM.binaryDigits m).map Int.ofNat).length
    · rw [← List.getElem_eq_getD (h := hk)]
      have hz := List.getElem_mem hk
      generalize ((IntRAM.binaryDigits m).map Int.ofNat)[k] = z at hz ⊢
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      have hv2 := Nat.digits_lt_base (by decide : 1 < 2)
        (by simpa [IntRAM.binaryDigits, hm.ne'] using hv)
      change 0 ≤ (v : ℤ) ∧ (v : ℤ) ≤ 1
      omega
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hk)]
  have hinit : rnSafe width (RandomIntRAM.initial inp) := by
    refine ⟨?_, fun _ ↦ ?_⟩
    · intro j
      change -(rnAllowance width 0) ≤ IntRAM.inputMemory inp j ∧
        IntRAM.inputMemory inp j ≤ rnAllowance width 0
      have hn : 0 ≤ (width : ℤ) := by positivity
      simp only [rnAllowance, Nat.cast_zero, zero_add, mul_one]
      by_cases hj : 3 ≤ j
      · have := hbits j hj
        omega
      · interval_cases j <;> simp [IntRAM.inputMemory,hser] <;> omega
    · exact ⟨hbits,hwidth⟩
  have safe (fuel : ℕ) : ∀ s ∈ (RandomIntRAM.run program RandomIntRAM.noOracles inp fuel).support,
      rnSafe width s := by
    induction fuel with
    | zero =>
      intro s hs
      have he : s = RandomIntRAM.initial inp := by simpa [RandomIntRAM.run] using hs
      exact he ▸ hinit
    | succ k ih =>
      intro s hs
      rw [RandomIntRAM.run] at hs
      obtain ⟨r, hr, hrs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      rw [step_eq_map_pathStep] at hrs
      obtain ⟨b, _, hb⟩ := (PMF.mem_support_map_iff _ _ _).mp hrs
      subst s
      exact rnSafe_pathStep width r b (ih r hr)
  intro fuel s hs j
  have hj := (safe fuel s hs).1 j
  have hbudget : rnAllowance width s.time ≤ 41 * (((IntRAM.serialize inp).length : ℤ) + s.time + 1)^2 := by
    rw [hlen]
    unfold rnAllowance
    push_cast
    have h1 : 0 ≤ (width : ℤ) := by positivity
    have h2 : 0 ≤ (s.time : ℤ) := by positivity
    nlinarith [sq_nonneg (width : ℤ), sq_nonneg (s.time : ℤ), mul_nonneg h1 h2]
  change (s.core.memory j).natAbs ≤ 41 * ((IntRAM.serialize inp).length+s.time+1)^2
  have hl : -(41 * (((IntRAM.serialize inp).length : ℤ) + s.time + 1)^2) ≤
      s.core.memory j := by omega
  have hu := hj.2.trans hbudget
  have hn : (((41 * ((IntRAM.serialize inp).length+s.time+1)^2 : ℕ) : ℤ)) =
      41 * (((IntRAM.serialize inp).length : ℤ)+s.time+1)^2 := by push_cast; ring
  omega

private theorem scan_length_value (bits : ℕ → Fin 2) (w : ℕ) :
    scanLength bits w = ((max 1 (prefixNat (fun i => (bits i).val) w).size : ℕ) : ℤ) := by
  induction w with
  | zero => simp [scanLength,prefixNat]
  | succ w ih =>
    rw [scanLength,ih]
    simpa only [Nat.cast_max, Nat.cast_one] using bitLengthCode_step (x:=fun i => (bits i).val) w (fun i _ => (bits i).isLt)

private theorem input_digit_lt (m i : ℕ) : (IntRAM.binaryDigits m).getD i 0 < 2 := by
  by_cases hi : i < (IntRAM.binaryDigits m).length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    simp only [Option.getD_some]
    generalize hz : (IntRAM.binaryDigits m)[i] = z
    have hx : z ∈ IntRAM.binaryDigits m := hz ▸ List.getElem_mem hi
    by_cases hm : m = 0
    · simp [IntRAM.binaryDigits,hm] at hx
      omega
    · simp only [IntRAM.binaryDigits, if_neg hm] at hx
      exact Nat.digits_lt_base (by decide) hx
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi)]

private theorem scan_comparison_value (m : ℕ) (hm : 0<m) (bits : ℕ → Fin 2) (k : ℕ) :
    scanComparison (integerInputDigit m) bits k =
      compareCode (prefixNat (fun i => (bits i).val) k)
        (prefixNat (fun i => (IntRAM.binaryDigits m).getD i 0) k) := by
  induction k with
  | zero => simp [scanComparison,prefixNat,compareCode]
  | succ k ih =>
    have hd : integerInputDigit m k = (((IntRAM.binaryDigits m).getD k 0 : ℕ) : ℤ) := by
      simp [integerInputDigit,inputBits,IntRAM.binaryDigits,hm.ne',List.getD_eq_getElem?_getD]
    rw [scanComparison,ih,hd]
    exact compareCode_step k (fun i _ => (bits i).isLt) (fun i _ => input_digit_lt m i)

private theorem word_value (m : ℕ) (v : Fin (2^m.size)) :
    prefixNat (fun i => (trialOffsets (tapeFor (finFunctionFinEquiv.symm v)) i).val) m.size = v.val := by
  let b := finFunctionFinEquiv.symm v
  let t := trialOffsets (tapeFor b)
  change prefixNat (fun i => (t i).val) m.size = v.val
  rw [← prefixNat_finWord _ _ (fun i _ => (t i).isLt)]
  have e : (fun i : Fin m.size => (⟨(t i.val).val,(t i.val).isLt⟩ : Fin 2)) = b := by
    funext i
    exact trialOffsets_tapeFor b i
  rw [e]
  exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply v)

private theorem word_comparison (m : ℕ) (hm : 0<m) (v : Fin (2^m.size)) :
    scanComparison (integerInputDigit m) (trialOffsets (tapeFor (finFunctionFinEquiv.symm v))) m.size < 0 ↔ v.val<m := by
  have hw : (IntRAM.binaryDigits m).length = m.size := by
    rw [binaryDigits_length,max_eq_right (Nat.size_pos.mpr hm)]
  have hp := prefixNat_binaryDigits m
  rw [hw] at hp
  rw [scan_comparison_value m hm, word_value, hp]
  unfold compareCode
  split_ifs <;> omega

private theorem output_word (bits : ℕ → Fin 2) (w : ℕ) (hw : 0 < w) (mem : IntRAM.Memory)
    (header : mem 0 = 1 ∧ mem 1 = 0 ∧ mem 2 = scanLength bits w)
    (digits : ∀ i < w, mem (3+i) = (bits i).val) :
    IntRAM.outputMatches mem [((prefixNat (fun i => (bits i).val) w : ℕ) : ℤ)] := by
  let y := prefixNat (fun i => (bits i).val) w
  have hlen : (IntRAM.binaryDigits y).length ≤ w := by
    rw [binaryDigits_length]
    exact max_le hw (Nat.size_le.mpr (prefixNat_lt _ _ (fun i _ => (bits i).isLt)))
  have hl : mem 2 = ((IntRAM.binaryDigits y).length : ℤ) := by
    rw [header.2.2, scan_length_value, binaryDigits_length]
  have encoded : IntRAM.serialize [(y:ℤ)] =
      1 :: 0 :: ((IntRAM.binaryDigits y).length : ℤ) :: (IntRAM.binaryDigits y).map Int.ofNat := by
    simp [IntRAM.serialize,IntRAM.serializeInteger]
  change IntRAM.outputMatches mem [(y:ℤ)]
  intro j hj
  rw [encoded] at hj ⊢
  cases j with
  | zero => simpa using header.1
  | succ j =>
    cases j with
    | zero => simpa using header.2.1
    | succ j =>
      cases j with
      | zero => simpa using hl
      | succ i =>
        have hi : i < (IntRAM.binaryDigits y).length := by simpa using hj
        have hd := digits i (hi.trans_le hlen)
        have hbit := prefixNat_canonical_digit hw (fun j _ => (bits j).isLt) (i:=i) hi
        change mem (i+3) = ((IntRAM.binaryDigits y).map Int.ofNat).getD i 0
        rw [Nat.add_comm i 3, hd]
        have hdig : (IntRAM.binaryDigits y)[i] = (bits i).val := by
          change (IntRAM.binaryDigits y).getD i 0 = _ at hbit
          simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using hbit
        simp [List.getD_eq_getElem?_getD,hi,hdig]

private theorem accept_numeric_word (m : ℕ) (hm : 0 < m) (i : Fin (2 ^ m.size))
    (hi : i.val < m) (st : RandomIntRAM.State)
    (start : ℕ) (sem : TrialSemantics m (tapeFor (finFunctionFinEquiv.symm i)) start st) :
    st.status = .done ∧ IntRAM.outputMatches st.core.memory [(i.val : ℤ)] := by
  have branch := sem.2
  rw [if_pos ((word_comparison m hm i).mpr hi)] at branch
  refine ⟨branch.1, ?_⟩
  let bits := trialOffsets (tapeFor (finFunctionFinEquiv.symm i))
  have h := output_word bits m.size (Nat.size_pos.mpr hm) st.core.memory branch.2.1 branch.2.2
  have hv : prefixNat (fun j => (bits j).val) m.size = i.val := word_value m i
  exact hv ▸ h

/-- Every accepted word halts with the canonical encoding of its numeric value. -/
theorem finish_accepted (m : ℕ) (hm : 0 < m) (s : RandomIntRAM.State) (hs : Ready m s)
    (i : Fin (2 ^ m.size)) (hi : i.val < m) :
    (finish m s (finFunctionFinEquiv.symm i)).status = .done ∧
      IntRAM.outputMatches (finish m s (finFunctionFinEquiv.symm i)).core.memory [(i.val : ℤ)] :=
  accept_numeric_word m hm i hi (finish m s (finFunctionFinEquiv.symm i)) s.time
    (one_trial_semantics m s (tapeFor (finFunctionFinEquiv.symm i)) hs)

/-- Rejected words restore the full loop invariant for a fresh independent trial. -/
theorem finish_rejected (m : ℕ) (hm : 0<m) (s : RandomIntRAM.State) (hs : Ready m s)
    (i : Fin (2^m.size)) (hi : m ≤ i.val) : Ready m (finish m s (finFunctionFinEquiv.symm i)) := by
  have h := (one_trial_semantics m s (tapeFor (finFunctionFinEquiv.symm i)) hs).2
  rwa [if_neg (fun hn => (Nat.not_lt.mpr hi) ((word_comparison m hm i).mp hn))] at h

/-- Replaying the first n bits of an infinite tape agrees with the concrete RN path. -/
private theorem replay_restrict (s : RandomIntRAM.State) (bits : ℕ → Fin 2) (n : ℕ) :
    RandomIntRAM.replayTape pathStep s n (fun i ↦ bits i.val) = pathRun bits s n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (pathStep (bits n)) ih

private def extendTape {n : ℕ} (t : Fin n → Fin 2) (i : ℕ) : Fin 2 :=
  if hi : i < n then t ⟨i, hi⟩ else 0

private theorem replay_extend (s : RandomIntRAM.State) (n : ℕ) (t : Fin n → Fin 2) :
    RandomIntRAM.replayTape pathStep s n t = pathRun (extendTape t) s n := by
  rw [← replay_restrict]
  congr 1
  funext i
  simp [extendTape, i.isLt]

/-- The initial input copy reaches a ready state with probability one. -/
theorem startup_support (m : ℕ) (hm : 0 < m) :
    ∀ s ∈ (RandomIntRAM.run program RandomIntRAM.noOracles [(m : ℤ)] (5 * m.size + 8)).support,
      s.status = .running ∧ Ready m s := by
  intro s hs
  let n := 5 * m.size + 8
  let start := RandomIntRAM.initial [(m : ℤ)]
  have he : RandomIntRAM.run program RandomIntRAM.noOracles [(m : ℤ)] n =
      RandomIntRAM.runSegment program start n := by
    simpa [RandomIntRAM.run, start] using RandomIntRAM.run_add_segment program [(m : ℤ)] 0 n
  change s ∈ (RandomIntRAM.run program RandomIntRAM.noOracles [(m : ℤ)] n).support at hs
  rw [he, RandomIntRAM.runSegment_eq_uniformTape program pathStep step_eq_map_pathStep] at hs
  obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
  rw [replay_extend]
  have ready := (initial_ready m hm (extendTape t)).1
  exact ⟨ready.1, ready⟩

/-- One fixed-length instruction block implements a uniform draw on all binary words
of the input width. The bit instruction occurs at offset 14i + 6 for bit i. -/
theorem trial_uniform_word (m : ℕ) (s : RandomIntRAM.State) (hs : Ready m s) :
    RandomIntRAM.runSegment program s (trialSteps m.size) =
      (PMF.uniformOfFintype (Fin (2 ^ m.size))).map
        (fun i ↦ finish m s (finFunctionFinEquiv.symm i)) := by
  let pos (i : Fin m.size) : Fin (trialSteps m.size) :=
    ⟨14 * i.val + 6, by have := i.isLt; dsimp [trialSteps]; omega⟩
  have inj : Function.Injective pos := by
    intro i j h
    have hv := congrArg Fin.val h
    change 14 * i.val + 6 = 14 * j.val + 6 at hv
    exact Fin.ext (by omega)
  apply RandomIntRAM.runSegment_selectedWord program pathStep step_eq_map_pathStep s pos inj
  intro t
  rw [replay_extend, pathRun_trial_finish m s _ hs]
  rw [Equiv.symm_apply_apply]
  congr 1
  funext i
  have h := (pos i).isLt
  simp [pos, trialOffsets, extendTape, h]

/-- The finite instruction block and the acceptance and rejection specifications yield
the exact law, almost-sure success, and a linear expected instruction bound. -/
theorem program_correct_of_finishes (m : ℕ) (hm : 0 < m)
    (ha : ∀ (s : RandomIntRAM.State), Ready m s → ∀ i : Fin (2 ^ m.size), i.val < m →
      (finish m s (finFunctionFinEquiv.symm i)).status = .done ∧
      IntRAM.outputMatches (finish m s (finFunctionFinEquiv.symm i)).core.memory [(i.val : ℤ)])
    (hr : ∀ (s : RandomIntRAM.State), Ready m s → ∀ i : Fin (2 ^ m.size), m ≤ i.val →
      Ready m (finish m s (finFunctionFinEquiv.symm i))) :
    RandomIntRAM.ExpectedWithin program [(m : ℤ)] (fun out ↦ ∃ y : ℕ, y < m ∧ out = [(y : ℤ)])
        (83 * m.size : ℝ≥0∞) 41 2 ∧
      ∀ y : ℕ, y < m → RandomIntRAM.outcomeProbability program RandomIntRAM.noOracles
        [(m : ℤ)] (fun out ↦ out = [(y : ℤ)]) = (m : ℝ≥0∞)⁻¹ := by
  let N := 2 ^ m.size
  have hw : 0 < m.size := Nat.size_pos.mpr hm
  have hmN : m ≤ N := (Nat.lt_size_self m).le
  have hN : N ≤ 2 * m := by
    have h := Nat.lt_size.mp (show m.size - 1 < m.size by omega)
    calc
      N = 2 ^ (m.size - 1) * 2 := by unfold N; rw [← pow_succ]; congr 1; omega
      _ ≤ 2 * m := by simpa [mul_comm] using Nat.mul_le_mul_right 2 h
  have hratio : (N : ℝ≥0∞) / m ≤ 2 := by
    apply (ENNReal.div_le_iff (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top m)).mpr
    exact_mod_cast hN
  have h := RandomIntRAM.uniformRejection_executes (N := 2 ^ m.size) (start := 5 * m.size + 8)
    (width := trialSteps m.size) hm hmN program_noOracle (by dsimp [trialSteps]; omega)
    (Ready m) (fun s i ↦ finish m s (finFunctionFinEquiv.symm i)) (startup_support m hm)
    (fun s _ hs ↦ trial_uniform_word m s hs) (fun s _ hs i hi ↦ ha s hs i hi)
    (fun s _ hs i hi ↦ ⟨(hr s hs i hi).1, hr s hs i hi⟩)
  obtain ⟨mass, time, exactLaw⟩ := h
  refine ⟨⟨program_noOracle, mass, ?_, program_storeBound m hm⟩, exactLaw⟩
  apply time.trans
  calc
    _ ≤ ((5 * m.size + 8 : ℕ) : ℝ≥0∞) + trialSteps m.size * 2 :=
      add_le_add le_rfl (mul_le_mul_right hratio _)
    _ ≤ 83 * m.size := by
      exact_mod_cast (show 5 * m.size + 8 + trialSteps m.size * 2 ≤ 83 * m.size by
        dsimp [trialSteps]; omega)

end RN


/-- RN output and random-bit complexity. The finite-machine runtime is verified below. -/
theorem rn_uniform_output_and_bit_count {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) [NeZero m]
    (draw : ℕ → Ω → Fin (2 ^ sourceRNWidth m))
    (hlaw : ∀ i, HasLaw (draw i)
      (PMF.uniformOfFintype (Fin (2 ^ sourceRNWidth m))).toMeasure μ)
    (hind : iIndepFun draw μ) :
    (∀ y : Fin m, μ {ω | sourceRNOutput m draw ω = y.val} = (m : ℝ≥0∞)⁻¹) ∧
    (∫⁻ ω, (sourceFirstAccept draw (sourceRNAccept m) ω + 1 : ℝ≥0∞) ∂μ) =
      (2 : ℝ≥0∞) ^ sourceRNWidth m / m ∧
    (∫⁻ ω, (sourceRNWidth m * (sourceFirstAccept draw (sourceRNAccept m) ω + 1) : ℝ≥0∞) ∂μ) ≤
      2 * sourceRNWidth m := by
  classical
  let w := sourceRNWidth m
  let N : ℕ := 2 ^ w
  let S := Fin N
  let q := PMF.uniformOfFintype S
  let A : Set S := sourceRNAccept m
  let oneCost (_ : S) : ℕ := 1
  let out (s : S) : ℕ := s.val
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hNpos : 0 < N := by
    dsimp [N]
    positivity
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hmpos.ne'
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hMt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmN : m ≤ N := Nat.le_pow_clog (by decide) m
  letI : Fintype A := Fintype.ofFinite A
  let e : Fin m ≃ A :=
    { toFun := fun x ↦ ⟨⟨x.val, x.isLt.trans_le hmN⟩, x.isLt⟩
      invFun := fun x ↦ ⟨x.val.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  have hA : MeasurableSet A := (Set.to_countable _).measurableSet
  have hcard : Fintype.card A = m := (Fintype.card_congr e.symm).trans (Fintype.card_fin m)
  have hMass : q.toMeasure A = (m : ℝ≥0∞) / (N : ℝ≥0∞) := by
    simpa only [S, hcard, Fintype.card_fin] using PMF.toMeasure_uniformOfFintype_apply A hA
  have hPos : 0 < q.toMeasure A := by
    rw [hMass]
    exact ENNReal.div_pos hm0 hNtop
  obtain ⟨_, _, hCount, _, hOutput⟩ :=
    generate_and_test_analysis μ q draw hlaw hind A hPos oneCost out
  have hCount' :
      (∫⁻ ω, (sourceFirstAccept draw A ω + 1 : ℝ≥0∞) ∂μ) = (N : ℝ≥0∞) / m := by
    simp only [Nat.cast_add, Nat.cast_one] at hCount
    rw [hCount, hMass, ENNReal.inv_div (Or.inl hNtop) (Or.inl hN0)]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    let z : S := ⟨y.val, y.isLt.trans_le hmN⟩
    have hset : ({s | out s = y.val} ∩ A) = ({z} : Set S) := by
      ext s
      change (s.val = y.val ∧ s.val < m) ↔ s = z
      constructor
      · exact fun hs ↦ Fin.ext hs.1
      · intro hs
        subst s
        exact ⟨rfl, y.isLt⟩
    have hsingle : q.toMeasure {z} = (N : ℝ≥0∞)⁻¹ := by
      rw [PMF.toMeasure_apply_singleton q z (measurableSet_singleton z)]
      exact (PMF.uniformOfFintype_apply z).trans (by rw [Fintype.card_fin])
    have ho := hOutput y.val
    change μ {ω | sourceRNOutput m draw ω = y.val} = q.toMeasure ({s | out s = y.val} ∩ A) /
      q.toMeasure A at ho
    rw [ho, hset, hsingle, hMass]
    have hden : (m : ℝ≥0∞) / N = (N : ℝ≥0∞)⁻¹ * m := ENNReal.div_eq_inv_mul
    have hcancel := ENNReal.mul_div_mul_left (1 : ℝ≥0∞) m
      (ENNReal.inv_ne_zero.mpr hNtop) (ENNReal.inv_ne_top.mpr hN0)
    simpa only [mul_one, ← hden, one_div] using hcancel
  · simpa only [A, N, w, Nat.cast_pow, Nat.cast_ofNat] using hCount'
  · have hNle : N ≤ 2 * m := by
      by_cases hm1 : m = 1
      · simp [N, w, sourceRNWidth, hm1, Nat.clog_one_right]
      · have hm' : 1 < m := by omega
        have hwpos : 0 < w := Nat.clog_pos (by decide) hm'
        have hwlt : 2 ^ (w - 1) < m := Nat.pow_pred_clog_lt_self (by decide) hm'
        have hw : N = 2 ^ (w - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hwpos)]
        rw [hw, mul_comm]
        exact Nat.mul_le_mul_left 2 hwlt.le
    have hNdiv : (N : ℝ≥0∞) / m ≤ 2 :=
      (ENNReal.div_le_iff hm0 hMt).mpr (by exact_mod_cast hNle)
    change (∫⁻ ω, (w : ℝ≥0∞) * ((sourceFirstAccept draw A ω : ℝ≥0∞) + 1) ∂μ) ≤ 2 * (w : ℝ≥0∞)
    rw [lintegral_const_mul' (w : ℝ≥0∞) _ (ENNReal.natCast_ne_top _), hCount']
    calc
      _ ≤ (w : ℝ≥0∞) * 2 := mul_le_mul_left' hNdiv _
      _ = _ := mul_comm _ _

/-- A finite fair-bit RAM program implements the source RN law in expected O(len m) actual instructions. -/
theorem rn_exists_actual_linear_time_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ m : ℕ, 0 < m →
      ANTLocal.RandomIntRAM.ExpectedWithin program [(m : ℤ)]
        (fun out => ∃ y : ℕ, y < m ∧ out = [(y : ℤ)])
        (K * m.size : ℝ≥0∞) C d ∧
      ∀ y : ℕ, y < m →
        ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
          [(m : ℤ)] (fun out => out = [(y : ℤ)]) = (m : ℝ≥0∞)⁻¹ := by
  refine ⟨RN.program, 41, 2, 83, by decide, by decide, ?_⟩
  intro m hm
  exact RN.program_correct_of_finishes m hm (RN.finish_accepted m hm) (RN.finish_rejected m hm)

end AntStatements.Ch9
