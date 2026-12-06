/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import Mathlib.Data.Nat.Log
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Digits.Lemmas
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- Canonical integer encoding of the source uniform ceil(log2m)-bit trial. -/
def sourceRNWidth (m : ℕ) : ℕ := Nat.clog 2 m

def sourceRNAccept (m : ℕ) : Set (Fin (2 ^ sourceRNWidth m)) := {s | s.val < m}

def sourceRNOutput {Ω : Type*} (m : ℕ) (draw : ℕ → Ω → Fin (2 ^ sourceRNWidth m))
    (ω : Ω) : ℕ := (draw (sourceFirstAccept draw (sourceRNAccept m) ω) ω).val

end AntStatements.Ch9

namespace ANTLocal.RandomIntRAM
open IntRAM
attribute [local instance] Classical.propDecidable

/-- Execute an actual segment of the program from a supplied machine state. -/
def runSegment (P : Program) (s : State) : ℕ → PMF State
  | 0 => PMF.pure s
  | n+1 => (runSegment P s n).bind (step P noOracles)

theorem run_add_segment (P : Program) (input : List ℤ) (t n : ℕ) :
    run P noOracles input (t+n) = (run P noOracles input t).bind (fun s => runSegment P s n) := by
  induction n with
  | zero => simp [runSegment]
  | succ n ih => rw [Nat.add_succ, run, ih, PMF.bind_bind]; rfl

/-- The integral against the actual discrete machine-state law, including zero-weight states. -/
def runMean (p : PMF State) (f : State → ℝ≥0∞) := ∑' s, p s * f s

private theorem mean_bind (p : PMF State) (k : State → PMF State) (f : State → ℝ≥0∞) :
    runMean (p.bind k) f = runMean p (fun s => runMean (k s) f) := by
  unfold runMean
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

private theorem mean_pure (s : State) (f : State → ℝ≥0∞) : runMean (PMF.pure s) f = f s := by
  classical
  unfold runMean
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]

private theorem mean_congr (p : PMF State) {f g : State → ℝ≥0∞}
    (h : ∀ s ∈ p.support, f s = g s) : runMean p f = runMean p g := by
  apply tsum_congr
  intro s
  by_cases hs : s ∈ p.support
  · rw [h s hs]
  · have hz : p s = 0 := by simpa [PMF.mem_support_iff] using hs
    simp [hz]

private theorem mean_mono (p : PMF State) {f g : State → ℝ≥0∞}
    (h : ∀ s ∈ p.support, f s ≤ g s) : runMean p f ≤ runMean p g := by
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases hs : s ∈ p.support
  · exact mul_le_mul_right (h s hs) _
  · have hz : p s = 0 := by simpa [PMF.mem_support_iff] using hs
    simp [hz]

private theorem mean_add (p : PMF State) (f g : State → ℝ≥0∞) :
    runMean p (fun s => f s + g s) = runMean p f + runMean p g := by
  simp only [runMean, mul_add, ENNReal.tsum_add]
private theorem mean_const (p : PMF State) (c : ℝ≥0∞) : runMean p (fun _ => c) = c := by
  simp only [runMean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
private theorem mean_scale (p : PMF State) (f : State → ℝ≥0∞) (c : ℝ≥0∞) :
    runMean p (fun s => f s * c) = runMean p f * c := by
  simp only [runMean, ← mul_assoc, ENNReal.tsum_mul_right]

def runningWeight (s : State) : ℝ≥0∞ := if s.status = .running then 1 else 0
def spent (s : State) : ℝ≥0∞ := s.time

private theorem step_clock {P : Program} (no : NoOracle P) (s v : State)
    (hv : v ∈ (step P noOracles s).support) : v.time = s.time + (if s.status = .running then 1 else 0) := by
  classical
  unfold step at hv
  split at hv
  · have hh := (PMF.mem_support_pure_iff ..).mp hv
    simp_all
  · rename_i h
    have hrun : s.status = .running := by simpa using h
    rw [if_pos hrun]
    split at hv
    · exact congrArg State.time ((PMF.mem_support_pure_iff ..).mp hv)
    · split at hv <;> exact congrArg State.time ((PMF.mem_support_pure_iff ..).mp hv)
    · split at hv
      · exact congrArg State.time ((PMF.mem_support_pure_iff ..).mp hv)
      · obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
        rfl
    · rename_i key start length output he
      have hm : Instr.oracle key start length output ∈ P := by
        by_cases hi : s.core.pc < P.length
        · rw [← he, ← List.getElem_eq_getD (h := hi)]
          exact List.getElem_mem _
        · rw [List.getD_eq_default _ _ (by omega)] at he
          contradiction
      exact (no key start length output hm).elim

theorem run_clock_succ (P : Program) (no : NoOracle P) (input : List ℤ) (n : ℕ) :
    runMean (run P noOracles input (n+1)) spent =
    runMean (run P noOracles input n) spent + runMean (run P noOracles input n) runningWeight := by
  rw [run, mean_bind, ← mean_add]
  apply mean_congr
  intro s _
  rw [← mean_const (step P noOracles s) (spent s + runningWeight s)]
  apply mean_congr
  intro v hv
  simp only [spent, runningWeight, step_clock no s v hv, Nat.cast_add]
  split <;> simp

theorem expectedTime_eq_running_tsum (P : Program) (no : NoOracle P) (input : List ℤ) :
    expectedTime P noOracles input = ∑' n, runMean (run P noOracles input n) runningWeight := by
  have h (n : ℕ) : runMean (run P noOracles input n) spent =
      ∑ j ∈ Finset.range n, runMean (run P noOracles input j) runningWeight := by
    induction n with
    | zero => simp [run,mean_pure,spent,initial]
    | succ n ih => rw [run_clock_succ P no, ih, Finset.sum_range_succ]
  unfold expectedTime
  change (⨆ n, runMean (run P noOracles input n) spent) = _
  simp_rw [h]
  exact ENNReal.tsum_eq_iSup_nat.symm

private theorem segment_absorbed (P : Program) (s : State) (hs : s.status ≠ .running) (n : ℕ) :
    runSegment P s n = PMF.pure s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runSegment, ih, step, hs]

private theorem segment_clock_le (P : Program) (no : NoOracle P) (s : State) (n : ℕ)
    (v : State) (hv : v ∈ (runSegment P s n).support) : v.time ≤ s.time + n := by
  induction n generalizing v with
  | zero =>
    have := (PMF.mem_support_pure_iff ..).mp hv
    simp [this]
  | succ n ih =>
    obtain ⟨u,hu,hv⟩ := (PMF.mem_support_bind_iff ..).mp hv
    have hu' := ih u hu
    have hv' := step_clock no u v hv
    split at hv' <;> omega

/-- Probability of a completed, correctly encoded output satisfying this predicate at a checkpoint. -/
def outputWeight (spec : List ℤ → Prop) (s : State) : ℝ≥0∞ :=
  if s.status = .done ∧ ∃ out, outputMatches s.core.memory out ∧ spec out then 1 else 0

private theorem outcome_as_mean (P : Program) (input : List ℤ) (spec : List ℤ → Prop) :
    outcomeProbability P noOracles input spec = ⨆ n, runMean (run P noOracles input n) (outputWeight spec) := by
  unfold outcomeProbability runMean outputWeight
  simp only [mul_ite, mul_one, mul_zero]

private theorem event_mono (P : Program) (input : List ℤ) (spec : List ℤ → Prop) :
    Monotone (fun n => runMean (run P noOracles input n) (outputWeight spec)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [run, mean_bind]
  apply mean_mono
  intro s _
  by_cases hs : s.status = .running
  · have hz : outputWeight spec s = 0 := by simp [outputWeight,hs]
    rw [hz]
    exact zero_le
  · simp [step, hs, mean_pure]

private theorem clock_mono (P : Program) (no : NoOracle P) (input : List ℤ) :
    Monotone (fun n => runMean (run P noOracles input n) spent) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [run_clock_succ P no]
  exact le_self_add

private theorem sup_at_rounds (f : ℕ → ℝ≥0∞) (hf : Monotone f) (start width : ℕ)
    (hw : 0 < width) : (⨆ n, f n) = ⨆ k, f (start + width*k) := by
  apply le_antisymm <;> apply iSup_le
  · intro n
    have hn : n ≤ width*n := by simpa using (Nat.mul_le_mul_right n hw)
    exact (hf (by omega : n ≤ start + width*n)).trans (le_iSup (fun k => f (start+width*k)) n)
  · exact fun k => le_iSup _ (start+width*k)

/-- One fixed-length retry block, checked only on its reachable loop-entry states.
The three fields describe finite executions of that block, independently of the
number of retries or the total running time. -/
structure RetryBlock (P : Program) (input : List ℤ) (start width : ℕ)
    (ready : State → Prop) (retry : ℝ≥0∞) : Prop where
  initial : ∀ s ∈ (run P noOracles input start).support, s.status = .running ∧ ready s
  closed : ∀ s, s.status = .running → ready s → ∀ v ∈ (runSegment P s width).support,
    v.status = .running → ready v
  continuation : ∀ s, s.status = .running → ready s →
    runMean (runSegment P s width) runningWeight = retry

variable {P : Program} {input : List ℤ} {start width : ℕ} {ready : State → Prop} {retry : ℝ≥0∞}

private theorem retry_ready (block : RetryBlock P input start width ready retry) (n : ℕ) :
    ∀ s ∈ (run P noOracles input (start + width*n)).support, s.status = .running → ready s := by
  induction n with
  | zero => simpa using fun s hs _ => (block.initial s hs).2
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, run_add_segment]
    intro s hs hrun
    obtain ⟨u,hu,hs⟩ := (PMF.mem_support_bind_iff ..).mp hs
    by_cases hur : u.status = .running
    · exact block.closed u hur (ih u hu hur) s hs hrun
    · rw [segment_absorbed P u hur width] at hs
      exact (hur (((PMF.mem_support_pure_iff ..).mp hs) ▸ hrun)).elim

private theorem retry_running (block : RetryBlock P input start width ready retry) (n : ℕ) :
    runMean (run P noOracles input (start+width*n)) runningWeight = retry^n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,pow_zero,←mean_const (run P noOracles input start) 1]
    apply mean_congr
    intro s hs
    simp [runningWeight,(block.initial s hs).1]
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,run_add_segment,mean_bind,pow_succ,← ih,← mean_scale]
    apply mean_congr
    intro s hs
    by_cases hr : s.status = .running
    · simpa [runningWeight,hr] using block.continuation s hr (retry_ready block n s hs hr)
    · simp [segment_absorbed P s hr,mean_pure,runningWeight,hr]

/-- A finite program with retry mass `retry` per block has the following bound in
its actual instruction clock (including the setup and every rejection). -/
theorem expectedTime_le_retryBlocks (no : NoOracle P) (hw : 0 < width)
    (block : RetryBlock P input start width ready retry) :
    expectedTime P noOracles input ≤ (start : ℝ≥0∞) + width * (1-retry)⁻¹ := by
  have upper (n : ℕ) :
      runMean (run P noOracles input (start+width*n)) spent ≤
        (start : ℝ≥0∞) + (∑ i ∈ Finset.range n, retry^i) * width := by
    induction n with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,Finset.range_zero,Finset.sum_empty,zero_mul,add_zero]
      rw [←mean_const (run P noOracles input start) (start : ℝ≥0∞)]
      apply mean_mono
      intro s hs
      have bridge := run_add_segment P input 0 start
      simp only [zero_add,run,PMF.pure_bind] at bridge
      rw [bridge] at hs
      have hb : s.time ≤ start := by simpa [initial] using segment_clock_le P no (initial input) start s hs
      change (s.time : ℝ≥0∞) ≤ start
      exact_mod_cast hb
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,run_add_segment,mean_bind,Finset.sum_range_succ,add_mul,← add_assoc]
      refine le_trans ?_ (add_le_add_left ih _)
      rw [←retry_running block n, ←mean_scale, ←mean_add]
      apply mean_mono
      intro s _
      by_cases hr : s.status = .running
      · simp only [runningWeight,hr,if_true,one_mul]
        rw [←mean_const (runSegment P s width) (spent s + width)]
        apply mean_mono
        intro v hv
        change (v.time : ℝ≥0∞) ≤ s.time + width
        exact_mod_cast segment_clock_le P no s width v hv
      · simp [segment_absorbed P s hr,mean_pure,runningWeight,hr]
  change (⨆ n, runMean (run P noOracles input n) spent) ≤ _
  rw [sup_at_rounds _ (clock_mono P no input) start width hw, mul_comm (width : ℝ≥0∞)]
  apply iSup_le
  intro n
  apply (upper n).trans
  apply add_le_add_right
  apply mul_le_mul_left
  rw [← ENNReal.tsum_geometric]
  exact ENNReal.sum_le_tsum _

/-- Exact probability of a selected serialized output from its finite one-block
success mass. The numerator can be the mass of one output or of all valid outputs. -/
theorem outcomeProbability_retryBlocks (hw : 0 < width)
    (block : RetryBlock P input start width ready retry) (spec : List ℤ → Prop) (a : ℝ≥0∞)
    (ok : ∀ s, s.status = .running → ready s →
      runMean (runSegment P s width) (outputWeight spec) = a) :
    outcomeProbability P noOracles input spec = (1-retry)⁻¹ * a := by
  have h (n : ℕ) : runMean (run P noOracles input (start+width*n)) (outputWeight spec) =
      ∑ i ∈ Finset.range n, retry^i * a := by
    induction n with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,Finset.range_zero,Finset.sum_empty]
      rw [←mean_const (run P noOracles input start) 0]
      apply mean_congr
      intro s hs
      simp [outputWeight,(block.initial s hs).1]
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,run_add_segment,mean_bind,Finset.sum_range_succ,
          ←ih,←retry_running block n,←mean_scale,←mean_add]
      apply mean_congr
      intro s hs
      by_cases hr : s.status = .running
      · simpa [outputWeight,runningWeight,hr] using ok s hr (retry_ready block n s hs hr)
      · simp [segment_absorbed P s hr,mean_pure,runningWeight,hr]
  rw [outcome_as_mean, sup_at_rounds _ (event_mono P input spec) start width hw]
  simp_rw [h]
  rw [← ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]


private theorem uniform_transport {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (e : X ≃ Y) : (PMF.uniformOfFintype X).map e = PMF.uniformOfFintype Y := by
  classical
  ext y
  rw [PMF.map_apply,PMF.uniformOfFintype_apply]
  simp_rw [PMF.uniformOfFintype_apply, show ∀ x, (y = e x) ↔ e.symm y = x from fun x => e.symm_apply_eq.symm]
  rw [tsum_ite_eq', Fintype.card_congr e]

private theorem uniform_pair {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    (PMF.uniformOfFintype X).bind (fun x => (PMF.uniformOfFintype Y).map fun y => (x,y)) =
      PMF.uniformOfFintype (X × Y) := by
  classical
  ext z
  obtain ⟨u,v⟩ := z
  rw [PMF.bind_apply, PMF.uniformOfFintype_apply]
  rw [tsum_eq_single u]
  · simp only [PMF.map_apply, PMF.uniformOfFintype_apply,Prod.mk.injEq,true_and,tsum_ite_eq']
    rw [Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv]
    · exact Or.inl (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0))
    · exact Or.inl (ENNReal.natCast_ne_top _)
  · intro b hb
    simp [PMF.map_apply,Ne.symm hb]

/-- Replay a finite tape of independent fair bits, one position per instruction.
Deterministic instructions can ignore their tape position. -/
def replayTape (next : Fin 2 → State → State) (s : State) :
    (n : ℕ) → (Fin n → Fin 2) → State
  | 0, _ => s
  | n+1, tape => next (tape (Fin.last n)) (replayTape next s n (Fin.init tape))

/-- A concrete deterministic interpretation of each coin outcome gives exactly
the original machine's finite-run PMF, including all ignored tape positions. -/
theorem runSegment_eq_uniformTape (P : Program) (next : Fin 2 → State → State)
    (hstep : ∀ s, step P noOracles s = (PMF.uniformOfFintype (Fin 2)).map (fun b => next b s))
    (s : State) (n : ℕ) :
    runSegment P s n = (PMF.uniformOfFintype (Fin n → Fin 2)).map (replayTape next s n) := by
  classical
  induction n with
  | zero => exact (PMF.map_const ..).symm
  | succ n ih =>
    let e := (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 2))
    rw [runSegment,ih, PMF.bind_map, ← uniform_transport e, PMF.map_comp,
        ← uniform_pair, PMF.map_bind]
    congr 1
    funext t
    change step P noOracles _ = _
    rw [hstep,PMF.map_comp]
    congr 1
    funext b
    simp [e, Function.comp_def, replayTape, Fin.snocEquiv, Fin.init]

/-- Selecting the instruction positions at which the program consumes its random
bits produces a uniform word, even if the block contains deterministic padding. -/
theorem uniformTape_select {n w : ℕ} (pos : Fin w → Fin n) (inj : Function.Injective pos) :
    (PMF.uniformOfFintype (Fin n → Fin 2)).map (fun tape i => tape (pos i)) =
      PMF.uniformOfFintype (Fin w → Fin 2) := by
  classical
  let other := {i : Fin n // i ∉ Set.range pos}
  let e : (Fin n → Fin 2) ≃ ((Fin w → Fin 2) × (other → Fin 2)) :=
    { toFun := fun t => (fun i => t (pos i), fun i => t i)
      invFun := fun z i => if h : i ∈ Set.range pos then z.1 h.choose else z.2 ⟨i,h⟩
      left_inv := by
        intro t
        funext i
        dsimp only
        split
        · next h => rw [h.choose_spec]
        · rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext i
          have h : pos i ∈ Set.range pos := ⟨i,rfl⟩
          simp only [dif_pos h]
          exact congrArg a (inj h.choose_spec)
        · funext i
          simp only [dif_neg i.property]
          rfl }
  change (PMF.uniformOfFintype _).map (Prod.fst ∘ e) = _
  rw [←PMF.map_comp,uniform_transport,←uniform_pair,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]
  calc
    _ = (PMF.uniformOfFintype (Fin w → Fin 2)).bind PMF.pure := by
      congr 1
      funext a
      exact PMF.map_const ..
    _ = _ := PMF.bind_pure _


/-- The little-endian word read at any injective set of instruction positions
is uniform on the full set of binary words of that width. -/
theorem runSegment_selectedWord (P : Program) (next : Fin 2 → State → State)
    (hstep : ∀ s, step P noOracles s = (PMF.uniformOfFintype (Fin 2)).map (fun b => next b s))
    (s : State) {n w : ℕ} (pos : Fin w → Fin n) (inj : Function.Injective pos)
    (finish : Fin (2^w) → State)
    (h : ∀ t, replayTape next s n t = finish (finFunctionFinEquiv (fun i => t (pos i)))) :
    runSegment P s n = (PMF.uniformOfFintype (Fin (2^w))).map finish := by
  rw [runSegment_eq_uniformTape P next hstep, show replayTape next s n =
    finish ∘ finFunctionFinEquiv ∘ (fun t i => t (pos i)) from funext h]
  rw [← PMF.map_comp, ← PMF.map_comp, uniformTape_select pos inj, uniform_transport]

/-- The common length header prevents two differently encoded natural outputs
from matching the same memory, including the single-zero representation. -/
theorem outputMatches_singleton_nat_injective {m : Memory} {a b : ℕ}
    (ha : outputMatches m [(a : ℤ)]) (hb : outputMatches m [(b : ℤ)]) : a = b := by
  have form (x : ℕ) : serialize [(x : ℤ)] =
      (1:ℤ) :: 0 :: ((binaryDigits x).length : ℤ) :: (binaryDigits x).map Int.ofNat := by
    simp [serialize,serializeInteger]
  have hlen' := (ha 2 (by simp [form])).symm.trans (hb 2 (by simp [form]))
  have hlen : (binaryDigits a).length = (binaryDigits b).length := by simpa [form] using hlen'
  have hd : binaryDigits a = binaryDigits b := by
    apply List.ext_getElem hlen
    intro i hi hj
    have hh := (ha (i+3) (by simp [form]; omega)).symm.trans (hb (i+3) (by simp [form]; omega))
    simpa [form, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hh
  have recover (x : ℕ) : Nat.ofDigits 2 (binaryDigits x) = x := by
    by_cases hx : x = 0
    · simp [binaryDigits,hx,Nat.ofDigits]
    · simp [binaryDigits,hx,Nat.ofDigits_digits]
  rw [← recover a,hd,recover]

private theorem mean_uniform_event {N : ℕ} [NeZero N] (finish : Fin N → State)
    (p : Fin N → Prop) (f : State → ℝ≥0∞) (h : ∀ i, f (finish i) = if p i then 1 else 0) :
    runMean ((PMF.uniformOfFintype (Fin N)).map finish) f =
      (Nat.card {i // p i} : ℝ≥0∞) / N := by
  classical
  rw [Nat.card_eq_fintype_card]
  unfold PMF.map
  rw [show runMean ((PMF.uniformOfFintype (Fin N)).bind (PMF.pure ∘ finish)) f =
    ∑' i : Fin N, PMF.uniformOfFintype (Fin N) i * f (finish i) by
      unfold runMean
      simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      simp_rw [mul_assoc,ENNReal.tsum_mul_left]
      exact tsum_congr fun i => by rw [show (∑' s, (PMF.pure ∘ finish) i s * f s) = f (finish i) from mean_pure ..]]
  simp_rw [h,PMF.uniformOfFintype_apply,Fintype.card_fin,mul_ite,mul_one,mul_zero,tsum_fintype]
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype,div_eq_mul_inv]

/-- A finite uniform candidate block suffices for all three book conclusions:
uniform encoded output, finite expected running time, and almost sure success. -/
theorem uniformRejection_executes {P : Program} {input : List ℤ} {m N start width : ℕ}
    [NeZero N] (hm : 0 < m) (hmN : m ≤ N) (no : NoOracle P) (hw : 0 < width)
    (ready : State → Prop) (finish : State → Fin N → State)
    (init : ∀ s ∈ (run P noOracles input start).support, s.status = .running ∧ ready s)
    (law : ∀ s, s.status = .running → ready s →
      runSegment P s width = (PMF.uniformOfFintype (Fin N)).map (finish s))
    (accepted : ∀ s, s.status = .running → ready s → ∀ i : Fin N, i.val < m →
      (finish s i).status = .done ∧ outputMatches (finish s i).core.memory [(i.val : ℤ)])
    (rejected : ∀ s, s.status = .running → ready s → ∀ i : Fin N, m ≤ i.val →
      (finish s i).status = .running ∧ ready (finish s i)) :
    outcomeProbability P noOracles input (fun out => ∃ y : ℕ, y < m ∧ out = [(y : ℤ)]) = 1 ∧
    expectedTime P noOracles input ≤ (start : ℝ≥0∞) + width * ((N : ℝ≥0∞) / m) ∧
    ∀ y : ℕ, y < m → outcomeProbability P noOracles input (fun out => out = [(y : ℤ)]) =
      (m : ℝ≥0∞)⁻¹ := by
  classical
  let q : ℝ≥0∞ := (N-m : ℕ) / (N : ℝ≥0∞)
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have htN := ENNReal.natCast_ne_top N
  have htm := ENNReal.natCast_ne_top m
  have hinv : (1-q)⁻¹ = (N : ℝ≥0∞) / m := by
    have sub : 1 - q = (m : ℝ≥0∞) / N := by
      apply (ENNReal.eq_div_iff hN0 htN).mpr
      rw [mul_comm (N : ℝ≥0∞), ENNReal.sub_mul (fun _ _ => htN), one_mul, show q * N = ((N-m : ℕ) : ℝ≥0∞) from ENNReal.div_mul_cancel hN0 htN]
      exact_mod_cast Nat.sub_sub_self hmN
    rw [sub,ENNReal.inv_div (Or.inl htN) (Or.inl hN0)]
  have cardA : Nat.card {i : Fin N // i.val < m} = m := by
    rw [Nat.card_eq_fintype_card]
    let e : {i : Fin N // i.val < m} ≃ Fin m :=
      {toFun := fun i => ⟨i.1,i.2⟩, invFun := fun i => ⟨⟨i,lt_of_lt_of_le i.isLt hmN⟩,i.isLt⟩,
       left_inv := fun _ => rfl, right_inv := fun _ => rfl}
    simpa using Fintype.card_congr e
  have block : RetryBlock P input start width ready q := by
    refine ⟨init, ?_, ?_⟩
    · intro s hr hd v hv hvr
      rw [law s hr hd] at hv
      obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
      by_cases hi : i.val < m
      · exact (by simpa [(accepted s hr hd i hi).1] using hvr : False).elim
      · exact (rejected s hr hd i (by omega)).2
    · intro s hr hd
      rw [law s hr hd, mean_uniform_event (finish s) (fun i => ¬ i.val < m) runningWeight]
      · have hc : Nat.card {i : Fin N // ¬ i.val < m} = N-m := by
          rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl, Fintype.card_fin, ← Nat.card_eq_fintype_card, cardA]
        rw [hc]
      · intro i
        by_cases hi : i.val < m
        · simp [runningWeight,hi,(accepted s hr hd i hi).1]
        · simp [runningWeight,hi,(rejected s hr hd i (by omega)).1]
  refine ⟨?_, ?_, ?_⟩
  · have mass := outcomeProbability_retryBlocks hw block (fun out => ∃ y : ℕ, y < m ∧ out = [(y : ℤ)]) (m/N) (by
      intro s hr hd
      rw [law s hr hd,mean_uniform_event (finish s) (fun i => i.val < m) _]
      · rw [cardA]
      intro i
      by_cases hi : i.val < m
      · obtain ⟨done,enc⟩ := accepted s hr hd i hi
        have ex : ∃ out, outputMatches (finish s i).core.memory out ∧ ∃ y : ℕ, y < m ∧ out = [(y : ℤ)] :=
          ⟨_,enc,i.val,hi,rfl⟩
        simp [outputWeight,done,ex,hi]
      · simp [outputWeight,hi,(rejected s hr hd i (by omega)).1])
    rw [mass,hinv,div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ = ((N : ℝ≥0∞)*(N : ℝ≥0∞)⁻¹) * ((m : ℝ≥0∞)*(m : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = 1 := by simp [ENNReal.mul_inv_cancel hN0 htN, ENNReal.mul_inv_cancel hm0 htm]
  · simpa [hinv] using expectedTime_le_retryBlocks no hw block
  · intro y hy
    let j : Fin N := ⟨y,lt_of_lt_of_le hy hmN⟩
    have mass := outcomeProbability_retryBlocks hw block (fun out => out = [(y : ℤ)]) ((N : ℝ≥0∞)⁻¹) (by
      intro s hr hd
      rw [law s hr hd,mean_uniform_event (finish s) (fun i => i = j) _]
      · simp [Nat.card_eq_fintype_card,Fintype.card_subtype,one_div]
      · intro i
        by_cases hi : i.val < m
        · obtain ⟨done,enc⟩ := accepted s hr hd i hi
          have match_iff : outputMatches (finish s i).core.memory [(y : ℤ)] ↔ i = j := by
            constructor
            · intro h
              exact Fin.ext (outputMatches_singleton_nat_injective enc h)
            · rintro rfl
              exact enc
          simp [outputWeight,done,match_iff]
        · have hne : i ≠ j := by rintro rfl; exact hi hy
          simp [outputWeight,(rejected s hr hd i (by omega)).1,hne])
    rw [mass,hinv,div_eq_mul_inv]
    rw [mul_right_comm, ENNReal.mul_inv_cancel hN0 htN,one_mul]

end ANTLocal.RandomIntRAM

namespace AntStatements.Ch9.RN
open ANTLocal.IntRAM
/-- Numeric value of the low k bits, in the same order as the memory array. -/
def prefixNat (bits : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, bits i * 2^i
def compareCode (a b : ℕ) : ℤ := if a < b then -1 else if a = b then 0 else 1

theorem prefixNat_succ (bits : ℕ → ℕ) (k : ℕ) :
    prefixNat bits (k+1) = prefixNat bits k + bits k * 2^k := Finset.sum_range_succ ..

theorem prefixNat_lt (bits : ℕ → ℕ) (k : ℕ) (h : ∀ i < k, bits i < 2) :
    prefixNat bits k < 2^k := by
  induction k with
  | zero => simp [prefixNat]
  | succ k ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hb := h k (by omega)
    rw [prefixNat_succ, pow_succ]
    interval_cases b : bits k <;> simp only [b,zero_mul,one_mul,add_zero] <;> omega

/-- The comparison register stores the sign of the difference of the two prefixes,
including the tie case. -/
theorem compareCode_step {x y : ℕ → ℕ} (k : ℕ) (hx : ∀ i ≤ k, x i < 2)
    (hy : ∀ i ≤ k, y i < 2) :
    let d : ℤ := (x k : ℤ) - y k
    compareCode (prefixNat x k) (prefixNat y k) * (1-d*d) + d =
      compareCode (prefixNat x (k+1)) (prefixNat y (k+1)) := by
  have hX := prefixNat_lt x k fun i hi => hx i hi.le
  have hY := prefixNat_lt y k fun i hi => hy i hi.le
  have xa := hx k le_rfl
  have ya := hy k le_rfl
  dsimp only
  rw [prefixNat_succ,prefixNat_succ]
  interval_cases a : x k <;> interval_cases b : y k <;>
    simp only [a,b,zero_mul,one_mul,Nat.cast_one,Nat.cast_zero,sub_zero,sub_self,zero_sub,
      zero_mul,mul_zero,sub_neg_eq_add,neg_mul_neg,one_mul,mul_one,add_zero,zero_add] <;>
    simp [compareCode] <;> split_ifs <;> omega

/-- Register for the canonical digit count, which is one even for output zero. -/
theorem bitLengthCode_step {x : ℕ → ℕ} (k : ℕ) (hx : ∀ i ≤ k, x i < 2) :
    let len : ℤ := max 1 (prefixNat x k).size
    len + ((k : ℤ)+1-len) * (x k : ℤ) = ((max 1 (prefixNat x (k+1)).size : ℕ) : ℤ) := by
  have hX := prefixNat_lt x k fun i hi => hx i hi.le
  have ha := hx k le_rfl
  dsimp only
  rw [prefixNat_succ]
  by_cases h : x k = 0
  · simp [h]
  have h1 : x k = 1 := by omega
  have hs : (prefixNat x k + 2^k).size = k+1 := by
    apply Nat.le_antisymm
    · apply Nat.size_le.mpr
      rw [pow_succ]
      omega
    · apply Nat.succ_le_of_lt
      exact Nat.lt_size.mpr (by omega)
  simp [h1,hs]

theorem binaryDigits_length (n : ℕ) : (binaryDigits n).length = max 1 n.size := by
  by_cases hz : n = 0
  · simp [binaryDigits,hz]
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  rw [binaryDigits,if_neg hz,max_eq_right (Nat.size_pos.mpr hn)]
  apply Nat.le_antisymm
  · by_contra! hg
    have hle : (2:ℕ)^(n.size+1) ≤ 2^(Nat.digits 2 n).length :=
      Nat.pow_le_pow_right (by decide) hg
    have := Nat.base_pow_length_digits_le 2 n (by decide) hz
    have := Nat.lt_size_self n
    rw [pow_succ] at hle
    omega
  · exact Nat.size_le.mpr (Nat.lt_base_pow_length_digits (by decide))

private theorem ofDigits_prefix (x : ℕ → ℕ) (k : ℕ) :
    Nat.ofDigits 2 ((List.range k).map x) = prefixNat x k := by
  induction k with
  | zero => simp [prefixNat,Nat.ofDigits]
  | succ k ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,Nat.ofDigits_append,
      Nat.ofDigits_singleton,List.length_map,List.length_range,ih,prefixNat_succ,mul_comm]

theorem prefixNat_binaryDigits (m : ℕ) :
    prefixNat (fun i => (binaryDigits m).getD i 0) (binaryDigits m).length = m := by
  rw [← ofDigits_prefix]
  have eq : (List.range (binaryDigits m).length).map (fun i => (binaryDigits m).getD i 0) = binaryDigits m := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  rw [eq]
  by_cases hm : m = 0
  · simp [hm,binaryDigits,Nat.ofDigits]
  · simp [binaryDigits,hm,Nat.ofDigits_digits]

theorem prefixNat_finWord (x : ℕ → ℕ) (w : ℕ) (h : ∀ i < w, x i < 2) :
    (finFunctionFinEquiv (fun i : Fin w => (⟨x i,h i i.isLt⟩ : Fin 2)) : ℕ) = prefixNat x w := by
  rw [finFunctionFinEquiv_apply, prefixNat, Finset.sum_range]

theorem prefixNat_canonical_digit {x : ℕ → ℕ} {w : ℕ} (hw : 0 < w) (h : ∀ i < w, x i < 2)
    {i : ℕ} (hi : i < (binaryDigits (prefixNat x w)).length) :
    (binaryDigits (prefixNat x w)).getD i 0 = x i := by
  let L := (List.range w).map x
  have hl : L.length = w := by simp [L]
  have hd : ∀ d ∈ L, d < 2 := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    exact h j (List.mem_range.mp hj)
  have hval : Nat.ofDigits 2 L = prefixNat x w := ofDigits_prefix ..
  let D := binaryDigits (prefixNat x w)
  have hwD : D.length ≤ w := by
    rw [show D = _ from rfl,binaryDigits_length]
    exact max_le hw (Nat.size_le.mpr (prefixNat_lt x w h))
  have hD : ∀ d ∈ D, d < 2 := by
    intro d hd
    by_cases hz : prefixNat x w = 0
    · simp [D,binaryDigits,hz] at hd
      omega
    · exact Nat.digits_lt_base (by decide) (by simpa [D,binaryDigits,hz] using hd)
  have hvD : Nat.ofDigits 2 D = prefixNat x w := by
    by_cases hz : prefixNat x w = 0
    · simp [D,binaryDigits,hz,Nat.ofDigits]
    · simp [D,binaryDigits,hz,Nat.ofDigits_digits]
  have hlaw : D ++ List.replicate (w-D.length) 0 = L := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2)
    · simp [hl,List.length_append]; omega
    · intro d hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hD _ hx
      · obtain rfl := (List.mem_replicate.mp hx).2
        decide
    · exact hd
    · rw [Nat.ofDigits_append_replicate_zero,hvD,hval]
  have hil : i < w := by
    rw [binaryDigits_length] at hi
    have hh := Nat.size_le.mpr (prefixNat_lt x w h)
    omega
  have hx : L.getD i 0 = x i := by simp [L,List.getD_eq_getElem?_getD,hil]
  rw [← hx,← hlaw]
  simp [D,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
end AntStatements.Ch9.RN

namespace ANTLocal.RandomIntRAM
open IntRAM
attribute [local instance] Classical.propDecidable

/-- Probabilities add over a finite set of distinct, canonically encoded natural outputs. -/
theorem outcomeProbability_nat_finset (P : Program) (input : List ℤ) (A : Finset ℕ) :
    outcomeProbability P noOracles input (fun out => ∃ y ∈ A, out = [(y : ℤ)]) =
      ∑ y ∈ A, outcomeProbability P noOracles input (fun out => out = [(y : ℤ)]) := by
  classical
  let setEvent (T : Finset ℕ) := fun out : List ℤ => ∃ y ∈ T, out = [(y : ℤ)]
  let oneEvent := fun y : ℕ => fun out : List ℤ => out = [(y : ℤ)]
  change outcomeProbability P noOracles input (setEvent A) = _
  induction A using Finset.induction_on with
  | empty =>
    rw [outcome_as_mean]
    simp [setEvent, runMean, outputWeight]
  | @insert x T hx ih =>
    rw [Finset.sum_insert hx, ← ih, outcome_as_mean, outcome_as_mean, outcome_as_mean]
    rw [ENNReal.iSup_add_iSup_of_monotone (event_mono P input _) (event_mono P input _)]
    congr 1
    funext n
    rw [← mean_add]
    apply mean_congr
    intro st _
    change outputWeight (setEvent (insert x T)) st = outputWeight (oneEvent x) st + outputWeight (setEvent T) st
    by_cases done : st.status = .done
    · by_cases enc : outputMatches st.core.memory [(x : ℤ)]
      · have none : ¬ ∃ y ∈ T, outputMatches st.core.memory [(y : ℤ)] := by
          rintro ⟨y, hy, he⟩
          exact hx ((outputMatches_singleton_nat_injective enc he) ▸ hy)
        have nok : ¬ ∃ out, outputMatches st.core.memory out ∧ setEvent T out := by
          rintro ⟨_, he, y, hy, rfl⟩
          exact none ⟨y, hy, he⟩
        have yes : ∃ out, outputMatches st.core.memory out ∧ setEvent (insert x T) out :=
          ⟨_, enc, x, Finset.mem_insert_self .., rfl⟩
        simp [outputWeight,oneEvent,done,yes,enc,nok]
      · have eqv : (∃ out, outputMatches st.core.memory out ∧ setEvent (insert x T) out) ↔
            ∃ out, outputMatches st.core.memory out ∧ setEvent T out := by
          constructor
          · rintro ⟨_, he, y, hy, rfl⟩
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact (enc he).elim
            · exact ⟨_, he, y, hy, rfl⟩
          · rintro ⟨_, he, y, hy, rfl⟩
            exact ⟨_, he, y, Finset.mem_insert_of_mem hy, rfl⟩
        simp [outputWeight,oneEvent,done,eqv,enc]
    · simp [outputWeight,done]
end ANTLocal.RandomIntRAM
