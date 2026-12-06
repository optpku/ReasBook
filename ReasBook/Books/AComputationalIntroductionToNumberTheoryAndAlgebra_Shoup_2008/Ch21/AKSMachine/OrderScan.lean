/-
Authors: Yankun Wang
-/

module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure

@[expose] public section
namespace AKS.OrderRAM

open ANTLocal.IntRAM

def block (b yes : ℕ) : Program :=
  [ .arithmetic .mul (.direct (b + 2)) (.direct (b + 1))
      (.direct (b + 3)),
    .arithmetic .div (.direct (b + 3)) (.direct b)
      (.direct (b + 4)),
    .arithmetic .mul (.direct (b + 4)) (.direct b)
      (.direct (b + 5)),
    .arithmetic .sub (.direct (b + 3)) (.direct (b + 5))
      (.direct (b + 2)),
    .branch .eq (.direct (b + 2)) (.constant 1) yes ]

structure Placed (P : Program) (pc b yes : ℕ) : Prop where
  mulInstr :
    P.getD pc .halt =
      .arithmetic .mul (.direct (b + 2)) (.direct (b + 1))
        (.direct (b + 3))
  divInstr :
    P.getD (pc + 1) .halt =
      .arithmetic .div (.direct (b + 3)) (.direct b)
        (.direct (b + 4))
  backInstr :
    P.getD (pc + 2) .halt =
      .arithmetic .mul (.direct (b + 4)) (.direct b)
        (.direct (b + 5))
  subInstr :
    P.getD (pc + 3) .halt =
      .arithmetic .sub (.direct (b + 3)) (.direct (b + 5))
        (.direct (b + 2))
  testInstr :
    P.getD (pc + 4) .halt =
      .branch .eq (.direct (b + 2)) (.constant 1) yes

private theorem getD_after_prefix (pre tail : Program) (i : ℕ) :
    (pre ++ tail).getD (pre.length + i) .halt = tail.getD i .halt := by
  induction pre with
  | nil => simp
  | cons ins pre ih =>
      have hi :
          (ins :: pre).length + i = (pre.length + i) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hi]
      exact ih

theorem block_placed (pre post : Program) (b yes : ℕ) :
    Placed (pre ++ block b yes ++ post) pre.length b yes := by
  have h (i : ℕ) :
      (pre ++ block b yes ++ post).getD (pre.length + i) .halt =
        (block b yes ++ post).getD i .halt := by
    simpa only [List.append_assoc] using
      getD_after_prefix pre (block b yes ++ post) i
  exact ⟨h 0, h 1, h 2, h 3, h 4⟩

def mulMemory (m : Memory) (b a x : ℕ) : Memory :=
  Function.update m (b + 3) ((a : ℤ) * (x : ℤ))

def divMemory (m : Memory) (b r a x : ℕ) : Memory :=
  Function.update (mulMemory m b a x) (b + 4)
    (((a * x) / r : ℕ) : ℤ)

def backMemory (m : Memory) (b r a x : ℕ) : Memory :=
  Function.update (divMemory m b r a x) (b + 5)
    ((((a * x) / r : ℕ) : ℤ) * (r : ℤ))

def outMemory (m : Memory) (b r a x : ℕ) : Memory :=
  Function.update (backMemory m b r a x) (b + 2)
    (((a * x) % r : ℕ) : ℤ)

/-- The specified trace is used only at times zero through five. -/
def trace (pc b yes : ℕ) (m : Memory) (r a x : ℕ) : ℕ → State
  | 0 => ⟨pc, m⟩
  | 1 => ⟨pc + 1, mulMemory m b a x⟩
  | 2 => ⟨pc + 2, divMemory m b r a x⟩
  | 3 => ⟨pc + 3, backMemory m b r a x⟩
  | 4 => ⟨pc + 4, outMemory m b r a x⟩
  | _ =>
      ⟨if (a * x) % r = 1 then yes else pc + 5,
        outMemory m b r a x⟩

private theorem decomposition (u r : ℕ) :
    u % r + (u / r) * r = u := by
  simpa only [Nat.mul_comm r (u / r)] using Nat.mod_add_div u r

variable {P : Program} {pc b yes r a x : ℕ} {m : Memory}

-- Normalize the same instruction semantics at each of the five addresses.
set_option maxHeartbeats 900000 in
private theorem trace_step
    (hP : Placed P pc b yes) (hr : 2 ≤ r)
    (hR : m b = (r : ℤ))
    (hX : m (b + 1) = (x : ℤ))
    (hA : m (b + 2) = (a : ℤ))
    (t : ℕ) (ht : t < 5) :
    step P (trace pc b yes m r a x t) =
      some (trace pc b yes m r a x (t + 1)) := by
  have hr0 : (r : ℤ) ≠ 0 := by omega
  have hdiv :
      Int.fdiv ((a : ℤ) * (x : ℤ)) (r : ℤ) =
        (((a * x) / r : ℕ) : ℤ) := by
    rw [← Int.natCast_mul, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]
  have hz :
      (((a * x) % r : ℕ) : ℤ) +
          (((a * x) / r : ℕ) : ℤ) * (r : ℤ) =
        (a : ℤ) * (x : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (fun v : ℕ => (v : ℤ)) (decomposition (a * x) r)
  have hsub :
      (a : ℤ) * (x : ℤ) -
          (((a * x) / r : ℕ) : ℤ) * (r : ℤ) =
        (((a * x) % r : ℕ) : ℤ) := by
    linarith only [hz]
  have hone :
      ((((a * x) % r : ℕ) : ℤ) = 1) ↔ (a * x) % r = 1 := by
    omega
  have mR : mulMemory m b a x b = (r : ℤ) := by
    simp [mulMemory, Function.update_of_ne (by omega : b ≠ b + 3), hR]
  have m3 : mulMemory m b a x (b + 3) = (a : ℤ) * (x : ℤ) := by
    simp [mulMemory]
  have dR : divMemory m b r a x b = (r : ℤ) := by
    simp [divMemory, Function.update_of_ne (by omega : b ≠ b + 4), mR]
  have d4 : divMemory m b r a x (b + 4) = (((a * x) / r : ℕ) : ℤ) := by
    simpa only [divMemory, Function.update_self]
  have b3 : backMemory m b r a x (b + 3) = (a : ℤ) * (x : ℤ) := by
    rw [backMemory, Function.update_of_ne (by omega : b + 3 ≠ b + 5),
      divMemory, Function.update_of_ne (by omega : b + 3 ≠ b + 4), m3]
  have b5 : backMemory m b r a x (b + 5) =
      (((a * x) / r : ℕ) : ℤ) * (r : ℤ) := by
    simp only [backMemory, Function.update_self]
  have o2 : outMemory m b r a x (b + 2) = (((a * x) % r : ℕ) : ℤ) := by
    simp only [outMemory, Function.update_self]
  interval_cases t
  · change step P ⟨pc, m⟩ = some ⟨pc + 1, mulMemory m b a x⟩
    simp only [step, hP.mulInstr, ANTLocal.IntRAM.read, address,
      arithmetic, hX, hA, Option.bind_some, mulMemory]
    try rfl
  · change step P ⟨pc + 1, mulMemory m b a x⟩ = some ⟨pc + 2, divMemory m b r a x⟩
    simp only [step, hP.divInstr, ANTLocal.IntRAM.read, address, arithmetic,
      m3, mR, hr0, if_false, hdiv, Option.bind_some, divMemory]
    try simp [hr0, hdiv, show r ≠ 0 by omega]
  · change step P ⟨pc + 2, divMemory m b r a x⟩ = some ⟨pc + 3, backMemory m b r a x⟩
    simp only [step, hP.backInstr, ANTLocal.IntRAM.read, address, arithmetic, d4, dR,
      Option.bind_some, backMemory]
    try rfl
  · change step P ⟨pc + 3, backMemory m b r a x⟩ = some ⟨pc + 4, outMemory m b r a x⟩
    simp only [step, hP.subInstr, ANTLocal.IntRAM.read, address, arithmetic, b3, b5,
      hsub, Option.bind_some, outMemory]
    try simp [hsub]
    apply congrArg (Function.update (backMemory m b r a x) (b + 2))
    rw [Int.emod_def, mul_comm (r : ℤ)]
  · change step P ⟨pc + 4, outMemory m b r a x⟩ =
      some ⟨if (a * x) % r = 1 then yes else pc + 5, outMemory m b r a x⟩
    simp only [step, hP.testInstr, ANTLocal.IntRAM.read, comparison, o2, Option.bind_some,
      decide_eq_true_eq, hone]
    try simp [hone]
    simp only [← Int.natCast_mul, ← Int.natCast_emod, hone,
      show pc + 4 + 1 = pc + 5 by omega]

/-- Every state in the five-instruction trace is an actual RAM state. -/
theorem run_trace
    (hP : Placed P pc b yes) (hr : 2 ≤ r)
    (hR : m b = (r : ℤ))
    (hX : m (b + 1) = (x : ℤ))
    (hA : m (b + 2) = (a : ℤ)) :
    ∀ t, t ≤ 5 →
      run P ⟨pc, m⟩ t = some (trace pc b yes m r a x t) := by
  intro t
  induction t with
  | zero =>
      intro _
      rfl
  | succ t ih =>
      intro ht
      rw [run, ih (by omega)]
      exact trace_step hP hr hR hX hA t (by omega)

/-- The block reaches its exit after five executed instructions. -/
theorem run_five
    (hP : Placed P pc b yes) (hr : 2 ≤ r)
    (hR : m b = (r : ℤ))
    (hX : m (b + 1) = (x : ℤ))
    (hA : m (b + 2) = (a : ℤ)) :
    run P ⟨pc, m⟩ 5 =
      some ⟨if (a * x) % r = 1 then yes else pc + 5,
        outMemory m b r a x⟩ := by
  exact run_trace hP hr hR hX hA 5 (by omega)

private theorem update_bound {m : Memory} {K : ℕ}
    (hm : ∀ cell, (m cell).natAbs ≤ K) (k : ℕ) (v : ℤ)
    (hv : v.natAbs ≤ K) :
    ∀ cell, ((Function.update m k v) cell).natAbs ≤ K := by
  intro cell
  by_cases hc : cell = k
  · subst cell
    simpa using hv
  · simpa [Function.update_apply, hc, Ne.symm hc] using hm cell

/--
The bound includes every cell, including initially nonzero scratch cells.
`B` is any uniform bound on the initial memory.
-/
private theorem trace_bound (B L : ℕ)
    (hm : ∀ cell, (m cell).natAbs ≤ B)
    (ha : a < r) (hx : x < r) :
    ∀ t, t ≤ 5 → ∀ cell,
      ((trace pc b yes m r a x t).memory cell).natAbs ≤
        max B (r * r + L + 8) := by
  let K := max B (r * r + L + 8)
  have hK : r * r ≤ K := by
    dsimp [K]
    calc
      r * r ≤ r * r + L + 8 := by omega
      _ ≤ max B (r * r + L + 8) := Nat.le_max_right _ _
  have hp : a * x ≤ r * r :=
    Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hx)
  have hq : (a * x) / r ≤ a * x := Nat.div_le_self _ _
  have hd := decomposition (a * x) r
  have hback : ((a * x) / r) * r ≤ a * x := by omega
  have hrem : (a * x) % r ≤ a * x := by omega
  have h0 : ∀ cell, (m cell).natAbs ≤ K :=
    fun cell => (hm cell).trans (Nat.le_max_left _ _)
  have h1 : ∀ cell, (mulMemory m b a x cell).natAbs ≤ K := by
    apply update_bound h0 (b + 3) ((a : ℤ) * (x : ℤ))
    rw [← Int.natCast_mul, Int.natAbs_natCast]
    exact hp.trans hK
  have h2 : ∀ cell, (divMemory m b r a x cell).natAbs ≤ K := by
    apply update_bound h1 (b + 4) (((a * x) / r : ℕ) : ℤ)
    simpa only [Int.natAbs_natCast] using hq.trans (hp.trans hK)
  have h3 : ∀ cell, (backMemory m b r a x cell).natAbs ≤ K := by
    apply update_bound h2 (b + 5)
      ((((a * x) / r : ℕ) : ℤ) * (r : ℤ))
    rw [← Int.natCast_mul, Int.natAbs_natCast]
    exact hback.trans (hp.trans hK)
  have h4 : ∀ cell, (outMemory m b r a x cell).natAbs ≤ K := by
    apply update_bound h3 (b + 2) (((a * x) % r : ℕ) : ℤ)
    simpa only [Int.natAbs_natCast] using hrem.trans (hp.trans hK)
  intro t ht
  interval_cases t
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h4

/-- Every intermediate state obeys the same register magnitude bound. -/
theorem run_bounded
    (hP : Placed P pc b yes) (hr : 2 ≤ r)
    (hR : m b = (r : ℤ))
    (hX : m (b + 1) = (x : ℤ))
    (hA : m (b + 2) = (a : ℤ))
    (B L : ℕ) (hm : ∀ cell, (m cell).natAbs ≤ B)
    (ha : a < r) (hx : x < r) :
    ∀ t, t ≤ 5 → ∀ s,
      run P ⟨pc, m⟩ t = some s →
      ∀ cell, (s.memory cell).natAbs ≤ max B (r * r + L + 8) := by
  intro t ht s hs cell
  have he : s = trace pc b yes m r a x t :=
    Option.some.inj (hs.symm.trans (run_trace hP hr hR hX hA t ht))
  rw [he]
  exact trace_bound B L hm ha hx t ht cell

private theorem trace_frame (t : ℕ) (ht : t ≤ 5) (cell : ℕ)
    (h2 : cell ≠ b + 2) (h3 : cell ≠ b + 3)
    (h4 : cell ≠ b + 4) (h5 : cell ≠ b + 5) :
    (trace pc b yes m r a x t).memory cell = m cell := by
  interval_cases t <;>
    simp [trace, mulMemory, divMemory, backMemory, outMemory,
      Function.update_apply, h2, h3, h4, h5,
      Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]

/-- All cells outside the four writable registers are framed at every time. -/
theorem run_frame
    (hP : Placed P pc b yes) (hr : 2 ≤ r)
    (hR : m b = (r : ℤ))
    (hX : m (b + 1) = (x : ℤ))
    (hA : m (b + 2) = (a : ℤ)) :
    ∀ t, t ≤ 5 → ∀ s,
      run P ⟨pc, m⟩ t = some s →
      ∀ cell,
        cell ≠ b + 2 → cell ≠ b + 3 →
        cell ≠ b + 4 → cell ≠ b + 5 →
        s.memory cell = m cell := by
  intro t ht s hs cell h2 h3 h4 h5
  have he : s = trace pc b yes m r a x t :=
    Option.some.inj (hs.symm.trans (run_trace hP hr hR hX hA t ht))
  rw [he]
  exact trace_frame t ht cell h2 h3 h4 h5

/-- In particular, an already encoded input prefix remains unchanged. -/
theorem encoded_prefix_preserved
    (hP : Placed P pc b yes) (hr : 2 ≤ r)
    (hR : m b = (r : ℤ))
    (hX : m (b + 1) = (x : ℤ))
    (hA : m (b + 2) = (a : ℤ))
    (input : List ℤ)
    (hsize : (serialize input).length ≤ b)
    (hmatch : outputMatches m input)
    (t : ℕ) (ht : t ≤ 5) (s : State)
    (hs : run P ⟨pc, m⟩ t = some s) :
    outputMatches s.memory input := by
  intro cell hc
  calc
    s.memory cell = m cell :=
      run_frame hP hr hR hX hA t ht s hs cell
        (by omega) (by omega) (by omega) (by omega)
    _ = (serialize input).getD cell 0 := hmatch cell hc

end AKS.OrderRAM

namespace AKS.OrderRAM

open ANTLocal.IntRAM

/-- The order scan checks its remaining count, uses the existing five-instruction
multiply-and-test block, and decrements the count when it needs another power. -/
def scanCode (pc b yes no : ℕ) : Program :=
  [.branch .eq (.direct (b + 6)) (.constant 0) no] ++ block b yes ++
    [.arithmetic .sub (.direct (b + 6)) (.constant 1) (.direct (b + 6)),
     .branch .eq (.constant 0) (.constant 0) pc]

/-- The order scan may be placed inside a larger RAM program. -/
structure ScanPlaced (P : Program) (pc b yes no : ℕ) : Prop where
  entry : P.getD pc .halt = .branch .eq (.direct (b + 6)) (.constant 0) no
  work : Placed P (pc + 1) b yes
  decrement :
    P.getD (pc + 6) .halt =
      .arithmetic .sub (.direct (b + 6)) (.constant 1) (.direct (b + 6))
  loopBack : P.getD (pc + 7) .halt = .branch .eq (.constant 0) (.constant 0) pc

/-- Any prefix fixes the location of the scan, and either exit may target the
rest of a caller's program. -/
theorem scan_placed (pre post : Program) (b yes no : ℕ) :
    ScanPlaced (pre ++ scanCode pre.length b yes no ++ post) pre.length b yes no := by
  have fetchAt (i : ℕ) :
      (pre ++ scanCode pre.length b yes no ++ post).getD (pre.length + i) .halt =
        (scanCode pre.length b yes no ++ post).getD i .halt := by
    simpa only [List.append_assoc] using
      getD_after_prefix pre (scanCode pre.length b yes no ++ post) i
  have work := block_placed
    (pre ++ [.branch .eq (.direct (b + 6)) (.constant 0) no])
    ([.arithmetic .sub (.direct (b + 6)) (.constant 1) (.direct (b + 6)),
      .branch .eq (.constant 0) (.constant 0) pre.length] ++ post) b yes
  refine ⟨fetchAt 0, ?_, fetchAt 6, fetchAt 7⟩
  simpa only [List.append_assoc, List.length_append, List.length_singleton, scanCode] using work

private def Magnitude (m : Memory) (K : ℕ) : Prop :=
  ∀ cell, (m cell).natAbs ≤ K

private def Stable (b : ℕ) (before after : Memory) : Prop :=
  ∀ cell, cell < b + 2 ∨ b + 6 < cell → after cell = before cell

private def ScanInvariant (P : Program) (b : ℕ) (s : State) (t K : ℕ) : Prop :=
  ∀ e ≤ t, ∀ w, run P s e = some w → Magnitude w.memory K ∧ Stable b s.memory w.memory

private theorem add_run (P : Program) (s : State) (t u : ℕ) :
    run P s (t + u) = (run P s t).bind (fun x => run P x u) := by
  induction u with
  | zero => cases run P s t <;> rfl
  | succ u ih => rw [Nat.add_succ, run, ih]; simp [run, Option.bind_assoc]

private theorem scan_join {P : Program} {s v w : State} {t u : ℕ}
    (one : run P s t = some v) (two : run P v u = some w) :
    run P s (t + u) = some w := by
  rw [add_run, one]
  exact two

private theorem scan_invariant_join {P : Program} {b t u K : ℕ} {s v : State}
    (route : run P s t = some v)
    (one : ScanInvariant P b s t K) (two : ScanInvariant P b v u K) :
    ScanInvariant P b s (t + u) K := by
  intro e he w path
  by_cases early : e ≤ t
  · exact one e early w path
  · have time : e = t + (e - t) := by omega
    rw [time, add_run, route] at path
    obtain ⟨safe, keep⟩ := two (e - t) (by omega) w path
    refine ⟨safe, fun i hi ↦ (keep i hi).trans ?_⟩
    exact (one t le_rfl v route).2 i hi

private theorem scan_invariant_one {P : Program} {b K : ℕ} {s v : State}
    (route : run P s 1 = some v) (old : Magnitude s.memory K)
    (new : Magnitude v.memory K) (keep : Stable b s.memory v.memory) :
    ScanInvariant P b s 1 K := by
  intro e he w path
  interval_cases e
  · cases path
    exact ⟨old, fun _ _ ↦ rfl⟩
  · rw [route] at path
    cases path
    exact ⟨new, keep⟩

private theorem scan_disjoint (b cell : ℕ) (hi : cell < b + 2 ∨ b + 6 < cell) :
    cell ≠ b + 2 ∧ cell ≠ b + 3 ∧ cell ≠ b + 4 ∧ cell ≠ b + 5 ∧ cell ≠ b + 6 := by
  omega

set_option maxHeartbeats 700000 in
private theorem scan_core (P : Program) (pc b yes no r x K : ℕ)
    (loc : ScanPlaced P pc b yes no) (hr : 2 ≤ r) (hx : x < r) :
    ∀ (L a : ℕ) (m : Memory), a < r → r * r + L + 8 ≤ K →
      m b = (r : ℤ) → m (b+1) = (x : ℤ) → m (b+2) = (a : ℤ) →
      m (b+6) = (L : ℤ) → Magnitude m K →
    ∃ t ≤ 8*L + 1, ∃ out,
      run P ⟨pc, m⟩ t = some ⟨if AKS.returnsToOne x r L a then yes else no, out⟩ ∧
      ScanInvariant P b ⟨pc, m⟩ t K := by
  intro L
  induction L with
  | zero =>
    intro a m ha hK mr mx ma ctr safe
    have route : run P ⟨pc, m⟩ 1 = some ⟨no, m⟩ := by
      change step P ⟨pc, m⟩ = _
      rw [step, loc.entry]
      simp [ANTLocal.IntRAM.read, comparison, ctr]
    refine ⟨1, by omega, m, ?_, scan_invariant_one route safe safe (fun _ _ ↦ rfl)⟩
    simpa [AKS.returnsToOne] using route
  | succ L ih =>
    intro a m ha hK mr mx ma ctr safe
    let a' := (a * x) % r
    let after := outMemory m b r a x
    have ctrPos : (L : ℤ) + 1 ≠ 0 := by omega
    have enter : run P ⟨pc, m⟩ 1 = some ⟨pc+1, m⟩ := by
      change step P ⟨pc, m⟩ = _
      rw [step, loc.entry]
      simp [ANTLocal.IntRAM.read, comparison, ctr, ctrPos]
    have entered := scan_invariant_one (b := b) enter safe safe (fun _ _ ↦ rfl)
    have blockRun : run P ⟨pc+1, m⟩ 5 =
        some ⟨if a' = 1 then yes else pc+6, after⟩ := by
      simpa only [a', after, show pc+1+5=pc+6 by omega] using run_five loc.work hr mr mx ma
    have blockSafe : ScanInvariant P b ⟨pc+1, m⟩ 5 K := by
      intro e he w route
      refine ⟨?_, ?_⟩
      · simpa only [Magnitude, max_eq_left hK] using
          run_bounded loc.work hr mr mx ma K (L+1) safe ha hx e he w route
      · intro cell hc
        obtain ⟨h2, h3, h4, h5, _⟩ := scan_disjoint b cell hc
        exact run_frame loc.work hr mr mx ma e he w route cell h2 h3 h4 h5
    have headRun := scan_join enter blockRun
    have headSafe := scan_invariant_join enter entered blockSafe
    by_cases hit : a'=1
    · have accepted : AKS.returnsToOne x r (L+1) a = true := by
        simp [AKS.returnsToOne, a'] at hit ⊢
        exact Or.inl hit
      refine ⟨6, by omega, after, ?_, headSafe⟩
      simpa only [if_pos hit, accepted, if_true] using headRun
    · have again : run P ⟨pc, m⟩ 6 = some ⟨pc+6, after⟩ := by
        simpa only [if_neg hit] using headRun
      have hafter := headSafe 6 le_rfl _ again
      have ctrAfter : after (b+6) = ((L+1:ℕ) : ℤ) :=
        (run_frame loc.work hr mr mx ma 5 le_rfl _ blockRun (b+6)
          (by omega) (by omega) (by omega) (by omega)).trans ctr
      let lowered := Function.update after (b+6) (L : ℤ)
      have decrement : run P ⟨pc+6, after⟩ 1 = some ⟨pc+7, lowered⟩ := by
        change step P ⟨pc+6, after⟩ = _
        rw [step, loc.decrement]
        simp [ANTLocal.IntRAM.read, arithmetic, address, ctrAfter, lowered,
          show pc+6+1=pc+7 by omega]
      have loweredBound : Magnitude lowered K := by
        apply update_bound hafter.1
        simpa only [Int.natAbs_natCast] using (show L ≤ K by omega)
      have lowerPreserve : Stable b after lowered := by
        intro cell hc
        change Function.update after (b+6) (L : ℤ) cell = after cell
        rw [Function.update_of_ne (scan_disjoint b cell hc).2.2.2.2]
      have decremented := scan_invariant_one decrement hafter.1 loweredBound lowerPreserve
      have jump : run P ⟨pc+7, lowered⟩ 1 = some ⟨pc, lowered⟩ := by
        change step P ⟨pc+7, lowered⟩ = _
        rw [step, loc.loopBack]
        simp [ANTLocal.IntRAM.read, comparison]
      have jumped := scan_invariant_one (b := b) jump loweredBound loweredBound (fun _ _ ↦ rfl)
      have cycle : run P ⟨pc, m⟩ 8 = some ⟨pc, lowered⟩ :=
        scan_join (scan_join again decrement) jump
      have cycleSafe : ScanInvariant P b ⟨pc, m⟩ 8 K :=
        scan_invariant_join (scan_join again decrement)
          (scan_invariant_join again headSafe decremented) jumped
      have last := cycleSafe 8 le_rfl _ cycle
      have lr : lowered b = (r : ℤ) := (last.2 b (Or.inl (by omega))).trans mr
      have lx : lowered (b+1) = (x : ℤ) := (last.2 (b+1) (Or.inl (by omega))).trans mx
      have la : lowered (b+2) = (a' : ℤ) := by
        simp [lowered, after, a', outMemory, Function.update_of_ne (show b+2 ≠ b+6 by omega)]
      have lc : lowered (b+6) = (L : ℤ) := by simp [lowered]
      obtain ⟨t, ht, out, rest, remain⟩ :=
        ih a' lowered (Nat.mod_lt _ (by omega)) (by omega) lr lx la lc loweredBound
      have recur : AKS.returnsToOne x r (L+1) a = AKS.returnsToOne x r L a' := by
        simp [AKS.returnsToOne, show (a*x)%r ≠ 1 from hit, a']
      rw [← recur] at rest
      exact ⟨8+t, by omega, out, scan_join cycle rest, scan_invariant_join cycle cycleSafe remain⟩

private theorem returnsToOne_reduce_multiplier (n r : ℕ) (L a : ℕ) :
    AKS.returnsToOne (n%r) r L a = AKS.returnsToOne n r L a := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih => simp [AKS.returnsToOne, ih, Nat.mul_mod_mod]

/-- A complete scan computes the source's `returnsToOne` test in at most
eight instructions per attempted power plus the final count test. The first
multiply starts at the supplied reduced power, and register `b+1` holds
`n % r`. All instructions preserve the modulus, multiplier, and cells outside
the five writable registers, and each intermediate magnitude is bounded. -/
theorem scan_executes (P : Program) (pc b yes no n r L a B : ℕ) (m : Memory)
    (loc : ScanPlaced P pc b yes no) (hr : 2 ≤ r) (ha : a < r)
    (mr : m b = (r : ℤ)) (mx : m (b+1) = ((n%r : ℕ) : ℤ))
    (ma : m (b+2) = (a : ℤ)) (ctr : m (b+6) = (L : ℤ))
    (safe : ∀ cell, (m cell).natAbs ≤ B) :
    ∃ t ≤ 8*L + 1, ∃ out,
      run P ⟨pc, m⟩ t = some ⟨if AKS.returnsToOne n r L a then yes else no, out⟩ ∧
      ∀ e ≤ t, ∀ w, run P ⟨pc, m⟩ e = some w →
        (∀ cell, (w.memory cell).natAbs ≤ max B (r * r + L + 8)) ∧
        (∀ cell, cell < b+2 ∨ b+6 < cell → w.memory cell = m cell) := by
  let K := max B (r*r+L+8)
  obtain ⟨t, ht, out, route, invariant⟩ :=
    scan_core P pc b yes no r (n%r) K loc hr (Nat.mod_lt _ (by omega)) L a m ha
      (Nat.le_max_right _ _) mr mx ma ctr (fun cell ↦ (safe cell).trans (Nat.le_max_left _ _))
  rw [returnsToOne_reduce_multiplier] at route
  exact ⟨t, ht, out, route, invariant⟩

end AKS.OrderRAM

end

public section

namespace AKS.OrderRAM

open ANTLocal.IntRAM

/-- In the coprime branch of the source admissibility test, the executed
order scan enters the success continuation exactly for an admissible modulus.
Its bounds hold at every executed instruction, including earlier exit. -/
theorem scan_coprime_admissibility (P : Program) (pc b accept reject n r B : ℕ)
    (m : Memory) (loc : ScanPlaced P pc b reject accept) (hr : 2 ≤ r)
    (coprime : n.Coprime r) (mr : m b = (r : ℤ))
    (mx : m (b+1) = ((n%r : ℕ) : ℤ)) (initial : m (b+2) = 1)
    (ctr : m (b+6) = (AKS.degreeBound n : ℤ))
    (safe : ∀ cell, (m cell).natAbs ≤ B) :
    ∃ t ≤ 8*AKS.degreeBound n+1, ∃ out,
      run P ⟨pc, m⟩ t = some ⟨if AKS.admissibleTest n r then accept else reject, out⟩ ∧
      (AKS.admissibleTest n r = true ↔ AKS.IsAdmissible n r) ∧
      ∀ e ≤ t, ∀ w, run P ⟨pc, m⟩ e = some w →
        (∀ cell, (w.memory cell).natAbs ≤ max B (r*r+AKS.degreeBound n+8)) ∧
        (∀ cell, cell < b+2 ∨ b+6 < cell → w.memory cell = m cell) := by
  obtain ⟨t, ht, out, route, invariant⟩ :=
    scan_executes P pc b reject accept n r (AKS.degreeBound n) 1 B m
      loc hr (by omega) mr mx (by simpa using initial) ctr safe
  refine ⟨t, ht, out, ?_, AKS.admissibleTest_spec n r (by omega), invariant⟩
  have hgcd : n.gcd r = 1 := coprime
  unfold AKS.admissibleTest
  rw [hgcd]
  cases h : AKS.returnsToOne n r (AKS.degreeBound n) 1 <;> simpa [h] using route

end AKS.OrderRAM

end
