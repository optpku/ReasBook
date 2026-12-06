/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_3_1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # Theorem 4.2.2: the complete bit-RAM extended Euclidean algorithm. -/


@[expose] public section

namespace ANT.Ch4.ScalarExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open ANT.Ch4.ThresholdEEA (nextRow)

/-- Scalar extended-Euclidean loop. Two rows are stored in cells 0–5.
Registers 6 and 7 hold a quotient and one product or difference. -/
def code (pc : ℕ) : Program :=
  [.branch .eq (.direct 1) (.constant 0) (pc + 15),
   .arithmetic .div (.direct 0) (.direct 1) (.direct 6),
   .arithmetic .mul (.direct 6) (.direct 1) (.direct 7),
   .arithmetic .sub (.direct 0) (.direct 7) (.direct 7),
   .arithmetic .add (.direct 1) (.constant 0) (.direct 0),
   .arithmetic .add (.direct 7) (.constant 0) (.direct 1),
   .arithmetic .mul (.direct 6) (.direct 3) (.direct 7),
   .arithmetic .sub (.direct 2) (.direct 7) (.direct 7),
   .arithmetic .add (.direct 3) (.constant 0) (.direct 2),
   .arithmetic .add (.direct 7) (.constant 0) (.direct 3),
   .arithmetic .mul (.direct 6) (.direct 5) (.direct 7),
   .arithmetic .sub (.direct 4) (.direct 7) (.direct 7),
   .arithmetic .add (.direct 5) (.constant 0) (.direct 4),
   .arithmetic .add (.direct 7) (.constant 0) (.direct 5),
   .branch .eq (.constant 0) (.constant 0) pc]

private def Frame (P : Program) (pc : ℕ) : Prop :=
  ∀ i < (code pc).length, P.getD (pc + i) .halt = (code pc).getD i .halt

/-- The two consecutive rows represented by the low registers. -/
structure StateRows (m : Memory) (u v : Euclid.Row) : Prop where
  prevR : m 0 = u.r
  currR : m 1 = v.r
  prevS : m 2 = u.s
  currS : m 3 = v.s
  prevT : m 4 = u.t
  currT : m 5 = v.t

private def RowBound (u : Euclid.Row) (M : ℕ) : Prop :=
  u.r ≤ M ∧ u.s.natAbs ≤ M ∧ u.t.natAbs ≤ M

private def Bounded (m : Memory) (B : ℕ) : Prop :=
  ∀ i, (m i).natAbs ≤ B

private def Between (P : Program) (s : State) (t B : ℕ) : Prop :=
  ∀ e ≤ t, ∀ v, run P s e = some v → Bounded v.memory B

private theorem bound_update {m : Memory} {i B : ℕ} {y : ℤ}
    (hm : Bounded m B) (hy : y.natAbs ≤ B) :
    Bounded (Function.update m i y) B := by
  intro j
  by_cases eq : j = i
  · subst j
    simpa using hy
  · simpa [Function.update_of_ne eq] using hm j

private theorem add_run (P : Program) (s : State) (t u : ℕ) :
    run P s (t+u) = (run P s t).bind (fun x => run P x u) := by
  induction u with
  | zero => cases run P s t <;> rfl
  | succ u ih => rw [Nat.add_succ, run, ih]; simp [run, Option.bind_assoc]

private theorem run_join {P : Program} {s v w : State} {t u : ℕ}
    (h : run P s t=some v) (r : run P v u=some w) :
    run P s (t+u)=some w := by rw [add_run, h];exact r

private theorem bound_join {P : Program} {s v : State} {t u B : ℕ}
    (h : run P s t=some v) (left : Between P s t B) (right : Between P v u B) :
    Between P s (t+u) B := by
  intro e he f trace
  by_cases stop : e ≤ t
  · exact left _ stop _ trace
  · have clock : e=t+(e-t) := by omega
    rw [clock, add_run, h] at trace
    exact right _ (by omega) _ trace

private theorem one_step {P : Program} {s u v : State} {t : ℕ}
    (h : run P s t=some u) (e : step P u=some v) :
    run P s (t+1)=some v := by simp [run, h, e]

set_option maxHeartbeats 650000 in
private theorem active_cycle (P : Program) (pc M B : ℕ) (m : Memory) (u v : Euclid.Row)
    (loc : Frame P pc) (rows : StateRows m u v) (pos : 0 < v.r)
    (bounds : RowBound u M ∧ RowBound v M ∧ RowBound (nextRow u v) M)
    (fits : M ≤ B ∧ M * M ≤ B) (safe : Bounded m B) :
    ∃ out, run P ⟨pc, m⟩ 15 = some ⟨pc, out⟩ ∧
      StateRows out v (nextRow u v) ∧
      (∀ i, 8 ≤ i → out i = m i) ∧ Between P ⟨pc, m⟩ 15 B := by
  let z := nextRow u v
  let q := u.r / v.r
  obtain ⟨r0, r1, s0, s1, t0, t1⟩ := rows
  obtain ⟨⟨ur, us, ut⟩, ⟨vr, vs, vt⟩, ⟨zr, zs, zt⟩⟩ := bounds
  have qZ : (u.r : ℤ).fdiv v.r = q := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]
  have remEq : (u.r : ℤ) - (q * v.r : ℕ) = z.r := by
    have r := Nat.mod_add_div u.r v.r
    have e : (z.r : ℤ) + (q * v.r : ℕ) = u.r := by
      exact_mod_cast (show u.r % v.r + (u.r / v.r) * v.r = u.r by simpa [mul_comm] using r)
    omega
  have remInt : (u.r : ℤ) - (q : ℤ) * v.r = z.r := by simpa only [Int.natCast_mul] using remEq
  have sq : u.s - (q : ℤ) * v.s = z.s := rfl
  have tq : u.t - (q : ℤ) * v.t = z.t := rfl
  have qa : q ≤ M := (Nat.div_le_self _ _).trans ur
  have R1 : run P ⟨pc, m⟩ 1 = some ⟨pc+1, m⟩ := by
    change step P ⟨pc, m⟩ = _
    rw [step, show P.getD pc .halt = (code pc).getD 0 .halt by
      simpa using loc 0 (by simp [code])]
    simp [code, IntRAM.read, comparison, r1, pos.ne']
  let m1 := Function.update m 6 (q : ℤ)
  have R2 : run P ⟨pc, m⟩ 2 = some ⟨pc+2, m1⟩ := by
    apply one_step R1
    rw [step, loc 1 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1,
      r0, r1, s0, s1, t0, t1, pos.ne', qZ]
  have B1 : Bounded m1 B := bound_update (y := (q : ℤ)) safe (by rw [Int.natAbs_natCast]; exact qa.trans fits.1)
  let m2 := Function.update m1 7 ((q * v.r : ℕ) : ℤ)
  have R3 : run P ⟨pc, m⟩ 3 = some ⟨pc+3, m2⟩ := by
    apply one_step R2
    rw [step, loc 2 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2,
      r0, r1, s0, s1, t0, t1, Int.natCast_mul]
  have B2 : Bounded m2 B := bound_update (y := ((q * v.r : ℕ) : ℤ)) B1 (by rw [Int.natAbs_natCast]; exact (Nat.mul_le_mul qa vr).trans fits.2)
  let m3 := Function.update m2 7 (z.r : ℤ)
  have R4 : run P ⟨pc, m⟩ 4 = some ⟨pc+4, m3⟩ := by
    apply one_step R3
    rw [step, loc 3 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3,
      r0, r1, s0, s1, t0, t1, remInt]
  have B3 : Bounded m3 B := bound_update (y := (z.r : ℤ)) B2 (by rw [Int.natAbs_natCast]; exact zr.trans fits.1)
  let m4 := Function.update m3 0 (v.r : ℤ)
  have R5 : run P ⟨pc, m⟩ 5 = some ⟨pc+5, m4⟩ := by
    apply one_step R4
    rw [step, loc 4 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4,
      r0, r1, s0, s1, t0, t1]
  have B4 : Bounded m4 B := bound_update (y := (v.r : ℤ)) B3 (by rw [Int.natAbs_natCast]; exact vr.trans fits.1)
  let m5 := Function.update m4 1 (z.r : ℤ)
  have R6 : run P ⟨pc, m⟩ 6 = some ⟨pc+6, m5⟩ := by
    apply one_step R5
    rw [step, loc 5 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5,
      r0, r1, s0, s1, t0, t1]
  have B5 : Bounded m5 B := bound_update (y := (z.r : ℤ)) B4 (by rw [Int.natAbs_natCast]; exact zr.trans fits.1)
  let m6 := Function.update m5 7 ((q : ℤ) * v.s : ℤ)
  have R7 : run P ⟨pc, m⟩ 7 = some ⟨pc+7, m6⟩ := by
    apply one_step R6
    rw [step, loc 6 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5, m6,
      r0, r1, s0, s1, t0, t1]
  have B6 : Bounded m6 B := bound_update (y := ((q : ℤ) * v.s : ℤ)) B5 (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact (Nat.mul_le_mul qa vs).trans fits.2)
  let m7 := Function.update m6 7 (z.s : ℤ)
  have R8 : run P ⟨pc, m⟩ 8 = some ⟨pc+8, m7⟩ := by
    apply one_step R7
    rw [step, loc 7 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5, m6, m7,
      r0, r1, s0, s1, t0, t1, sq]
  have B7 : Bounded m7 B := bound_update (y := (z.s : ℤ)) B6 (by exact zs.trans fits.1)
  let m8 := Function.update m7 2 (v.s : ℤ)
  have R9 : run P ⟨pc, m⟩ 9 = some ⟨pc+9, m8⟩ := by
    apply one_step R8
    rw [step, loc 8 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5, m6, m7, m8,
      r0, r1, s0, s1, t0, t1]
  have B8 : Bounded m8 B := bound_update (y := (v.s : ℤ)) B7 (by exact vs.trans fits.1)
  let m9 := Function.update m8 3 (z.s : ℤ)
  have R10 : run P ⟨pc, m⟩ 10 = some ⟨pc+10, m9⟩ := by
    apply one_step R9
    rw [step, loc 9 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5, m6, m7, m8, m9,
      r0, r1, s0, s1, t0, t1]
  have B9 : Bounded m9 B := bound_update (y := (z.s : ℤ)) B8 (by exact zs.trans fits.1)
  let m10 := Function.update m9 7 ((q : ℤ) * v.t : ℤ)
  have R11 : run P ⟨pc, m⟩ 11 = some ⟨pc+11, m10⟩ := by
    apply one_step R10
    rw [step, loc 10 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10,
      r0, r1, s0, s1, t0, t1]
  have B10 : Bounded m10 B := bound_update (y := ((q : ℤ) * v.t : ℤ)) B9 (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact (Nat.mul_le_mul qa vt).trans fits.2)
  let m11 := Function.update m10 7 (z.t : ℤ)
  have R12 : run P ⟨pc, m⟩ 12 = some ⟨pc+12, m11⟩ := by
    apply one_step R11
    rw [step, loc 11 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11,
      r0, r1, s0, s1, t0, t1, tq]
  have B11 : Bounded m11 B := bound_update (y := (z.t : ℤ)) B10 (by exact zt.trans fits.1)
  let m12 := Function.update m11 4 (v.t : ℤ)
  have R13 : run P ⟨pc, m⟩ 13 = some ⟨pc+13, m12⟩ := by
    apply one_step R12
    rw [step, loc 12 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12,
      r0, r1, s0, s1, t0, t1]
  have B12 : Bounded m12 B := bound_update (y := (v.t : ℤ)) B11 (by exact vt.trans fits.1)
  let m13 := Function.update m12 5 (z.t : ℤ)
  have R14 : run P ⟨pc, m⟩ 14 = some ⟨pc+14, m13⟩ := by
    apply one_step R13
    rw [step, loc 13 (by simp [code])]
    simp [code, IntRAM.read, address, arithmetic, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13,
      r0, r1, s0, s1, t0, t1]
  have B13 : Bounded m13 B := bound_update (y := (z.t : ℤ)) B12 (by exact zt.trans fits.1)
  have R15 : run P ⟨pc, m⟩ 15 = some ⟨pc, m13⟩ := by
    apply one_step R14
    rw [step, loc 14 (by simp [code])]
    simp [code, IntRAM.read, comparison]
  have final : StateRows m13 v z := by
    constructor <;> simp [m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]
  refine ⟨m13, R15, final, ?_, ?_⟩
  · intro i hi
    simp [m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1,
      Function.update_of_ne (show i ≠ 0 by omega), Function.update_of_ne (show i ≠ 1 by omega),
      Function.update_of_ne (show i ≠ 2 by omega), Function.update_of_ne (show i ≠ 3 by omega),
      Function.update_of_ne (show i ≠ 4 by omega), Function.update_of_ne (show i ≠ 5 by omega),
      Function.update_of_ne (show i ≠ 6 by omega), Function.update_of_ne (show i ≠ 7 by omega)]
  · intro e le st path
    interval_cases e
    · cases path; exact safe
    · rw [R1] at path; cases path; exact safe
    · rw [R2] at path; cases path; exact B1
    · rw [R3] at path; cases path; exact B2
    · rw [R4] at path; cases path; exact B3
    · rw [R5] at path; cases path; exact B4
    · rw [R6] at path; cases path; exact B5
    · rw [R7] at path; cases path; exact B6
    · rw [R8] at path; cases path; exact B7
    · rw [R9] at path; cases path; exact B8
    · rw [R10] at path; cases path; exact B9
    · rw [R11] at path; cases path; exact B10
    · rw [R12] at path; cases path; exact B11
    · rw [R13] at path; cases path; exact B12
    · rw [R14] at path; cases path; exact B13
    · rw [R15] at path; cases path; exact B13

private inductive Schedule : List Euclid.Row → Prop
  | stop (u v : Euclid.Row) (zero : v.r = 0) : Schedule [u, v]
  | advance (u v : Euclid.Row) (xs : List Euclid.Row) (positive : 0 < v.r)
      (tail : Schedule (v :: nextRow u v :: xs)) :
      Schedule (u :: v :: nextRow u v :: xs)

private def rebase (q : ℤ) (row : Euclid.Row) : Euclid.Row :=
  ⟨row.r, row.t, row.s - q * row.t⟩

private theorem nextRow_rebase (q : ℤ) (u v : Euclid.Row) :
    nextRow (rebase q u) (rebase q v) = rebase q (nextRow u v) := by
  simp only [nextRow, rebase, Euclid.Row.mk.injEq, true_and]
  ring

private theorem schedule_rebase {xs : List Euclid.Row} (h : Schedule xs) (q : ℤ) :
    Schedule (xs.map (rebase q)) := by
  induction h with
  | stop u v zero => exact Schedule.stop (rebase q u) (rebase q v) zero
  | advance u v xs positive tail ih =>
    simp only [List.map_cons] at ih ⊢
    rw [← nextRow_rebase] at ih ⊢
    exact Schedule.advance (rebase q u) (rebase q v) _ positive ih

private theorem traceHead (a b : ℕ) : ∃ L, Euclid.trace a b = ⟨a, 1, 0⟩ :: L := by
  by_cases h : b = 0
  · subst b
    simp [Euclid.trace]
  · rw [Euclid.trace, dif_neg h]
    exact ⟨_, rfl⟩

private theorem traceHeads (a b : ℕ) :
    ∃ L, Euclid.trace a b = ⟨a, 1, 0⟩ :: ⟨b, 0, 1⟩ :: L := by
  by_cases h : b = 0
  · subst b
    simp [Euclid.trace]
  · obtain ⟨L, hL⟩ := traceHead b (a % b)
    rw [Euclid.trace, dif_neg h, hL, List.map_cons]
    simp

private theorem schedule_trace (a b : ℕ) : Schedule (Euclid.trace a b) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases bz : b = 0
    · subst b
      rw [Euclid.trace, dif_pos rfl]
      exact Schedule.stop _ _ rfl
    · have hb : 0 < b := Nat.pos_iff_ne_zero.mpr bz
      obtain ⟨xs, he⟩ := traceHeads b (a % b)
      have tail := schedule_rebase (ih _ (Nat.mod_lt a hb) b) (a / b : ℕ)
      let q : ℤ := (a / b : ℕ)
      have first : rebase q ⟨b, 1, 0⟩ = ⟨b, 0, 1⟩ := by simp [rebase]
      have second : rebase q ⟨a % b, 0, 1⟩ = nextRow ⟨a, 1, 0⟩ ⟨b, 0, 1⟩ := by
        simp [rebase, nextRow, q]
      change Schedule ((Euclid.trace b (a % b)).map (rebase q)) at tail
      rw [he, List.map_cons, List.map_cons, first, second] at tail
      rw [Euclid.trace, dif_neg bz]
      change Schedule (⟨a, 1, 0⟩ :: (Euclid.trace b (a % b)).map (rebase q))
      rw [he, List.map_cons, List.map_cons, first, second]
      exact Schedule.advance _ _ _ hb tail

private def penultimate (xs : List Euclid.Row) : Euclid.Row :=
  xs.getD (xs.length-2) ⟨0, 0, 0⟩

private def clock (xs : List Euclid.Row) : ℕ :=
  15 * (xs.length-2) + 1

private theorem run_schedule (P : Program) (pc M B : ℕ) (loc : Frame P pc)
    (fits : M ≤ B ∧ M*M ≤ B) {xs : List Euclid.Row} (schedule : Schedule xs) :
    ∀ (m : Memory), (∀ u v rest, xs = u::v::rest → StateRows m u v) →
      Bounded m B → (∀ x ∈ xs, RowBound x M) →
      ∃ out last, run P ⟨pc, m⟩ (clock xs) = some ⟨pc+15, out⟩ ∧
        StateRows out (penultimate xs) last ∧ last.r = 0 ∧
        (∀ i, 8 ≤ i → out i = m i) ∧ Between P ⟨pc, m⟩ (clock xs) B := by
  induction schedule with
  | stop u v zero =>
    intro m input safe bounds
    have row := input u v [] rfl
    have ht : clock [u, v] = 1 := rfl
    have h : run P ⟨pc, m⟩ 1 = some ⟨pc+15, m⟩ := by
      change step P ⟨pc, m⟩ = _
      rw [step, show P.getD pc .halt = (code pc).getD 0 .halt by
        simpa using loc 0 (by simp [code])]
      simp [code, IntRAM.read, comparison, row.currR, zero]
    refine ⟨m, v, ht ▸ h, row, zero, fun _ _ ↦ rfl, ?_⟩
    intro e he st trace
    rw [ht] at he
    interval_cases e
    · cases trace; exact safe
    · rw [h] at trace; cases trace; exact safe
  | advance u v xs positive tail ih =>
    let z := nextRow u v
    intro m input safe bounds
    have rows := input u v (z::xs) rfl
    obtain ⟨after, he, hr, hm, hbounded⟩ := active_cycle P pc M B m u v loc rows positive
      ⟨bounds u (by simp), bounds v (by simp), bounds z (by simp [z])⟩ fits safe
    have afterSafe := hbounded 15 le_rfl _ he
    have tailRows : ∀ r s rest, v::z::xs = r::s::rest → StateRows after r s := by
      intro r s rest eq
      obtain ⟨rfl, heq⟩ := List.cons.inj eq
      obtain ⟨rfl, _⟩ := List.cons.inj heq
      exact hr
    obtain ⟨out, last, hout, hstate, zero, hpreserve, hsafe⟩ := ih after tailRows afterSafe
      (fun x mem ↦ bounds x (List.mem_cons_of_mem _ mem))
    have timeEq : clock (u::v::z::xs) = 15 + clock (v::z::xs) := by
      unfold clock
      simp only [List.length_cons]
      omega
    have rowEq : penultimate (u::v::z::xs) = penultimate (v::z::xs) := by
      unfold penultimate
      have index : (u::v::z::xs).length-2 = ((v::z::xs).length-2)+1 := by
        simp only [List.length_cons]
        omega
      rw [index, List.getD_cons_succ]
    refine ⟨out, last, ?_, ?_, zero, fun i hi ↦ (hpreserve i hi).trans (hm i hi), ?_⟩
    · rw [timeEq]
      exact run_join he hout
    · exact rowEq ▸ hstate
    · rw [timeEq]
      exact bound_join he hbounded hsafe

/-- Actual scalar extended-Euclidean execution. For sufficiently large scalar
registers, the loop exits with the exact gcd and both source-trace Bézout
coefficients, the terminal row, and all cells above its scratch registers
preserved. The bound holds at every intermediate instruction. -/
theorem executes (P : Program) (pc a b B : ℕ) (m : Memory)
    (loc : ∀ i < (code pc).length, P.getD (pc+i) .halt = (code pc).getD i .halt)
    (order : b ≤ a) (capacity : (max 1 a) * (max 1 a) ≤ B)
    (input : StateRows m ⟨a, 1, 0⟩ ⟨b, 0, 1⟩)
    (safe : ∀ i, (m i).natAbs ≤ B) :
    ∃ out last,
      run P ⟨pc, m⟩ (15 * Euclid.divisions a b + 1) = some ⟨pc+15, out⟩ ∧
      StateRows out (Euclid.result a b) last ∧ last.r = 0 ∧
      out 0 = (Nat.gcd a b : ℤ) ∧
      (a : ℤ) * out 2 + (b : ℤ) * out 4 = (Nat.gcd a b : ℤ) ∧
      (∀ i, 8 ≤ i → out i = m i) ∧
      (∀ e ≤ 15 * Euclid.divisions a b + 1, ∀ v, run P ⟨pc, m⟩ e = some v →
        ∀ i, (v.memory i).natAbs ≤ B) := by
  have fit : max 1 a ≤ B :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < max 1 a)).trans capacity
  obtain ⟨initial, heads⟩ := traceHeads a b
  have seed : ∀ u v rest, Euclid.trace a b = u::v::rest → StateRows m u v := by
    intro u v rest eq
    rw [heads] at eq
    obtain ⟨rfl, he⟩ := List.cons.inj eq
    obtain ⟨rfl, _⟩ := List.cons.inj he
    exact input
  have all : ∀ x ∈ Euclid.trace a b, RowBound x (max 1 a) := by
    intro row mem
    obtain ⟨hr, hs, ht⟩ := euclid_trace_row_bounds a b order row mem
    exact ⟨hr.trans (le_max_right 1 a), hs.trans (max_le_max le_rfl order), ht⟩
  obtain ⟨out, last, path, rows, zero, preserve, interior⟩ :=
    run_schedule P pc (max 1 a) B loc ⟨fit, capacity⟩ (schedule_trace a b) m seed safe all
  have hg := Euclid.result_gcd a b order
  have hbez := Euclid.trace_bezout a b order (Euclid.divisions a b) (by omega)
  change (a : ℤ) * (Euclid.result a b).s + (b : ℤ) * (Euclid.result a b).t =
    ((Euclid.result a b).r : ℤ) at hbez
  change StateRows out (Euclid.result a b) last at rows
  refine ⟨out, last, path, rows, zero, ?_, ?_, preserve, interior⟩
  · rw [rows.prevR, hg]
  · rw [rows.prevS, rows.prevT, ← hg]
    exact hbez

/-- Exact scalar instruction count bounded in terms of the smaller input. -/
theorem instruction_count_le (a b : ℕ) (order : b ≤ a) :
    15 * Euclid.divisions a b + 1 ≤ 30 * b.size + 16 := by
  have hlen := euclid_trace_length_le a b order
  unfold Euclid.divisions
  omega

end ANT.Ch4.ScalarExtendedEuclid

namespace ANT.Ch4.ScalarBezoutOutput

open ANTLocal ANTLocal.IntRAM
open ANT.Ch4.ScalarExtendedEuclid (Bounded Between bound_update run_join bound_join one_step)

/-- Little-endian digit loop with the three work registers above its destination. -/
def outDigitsCode (pc base : ℕ) : Program :=
  [.halt,
   .arithmetic .div (.direct base) (.constant 2) (.direct (base + 2)),
   .arithmetic .mul (.direct (base + 2)) (.constant 2) (.direct (base + 2)),
   .arithmetic .sub (.direct base) (.direct (base + 2)) (.direct base),
   .arithmetic .add (.direct base) (.constant 0) (.indirect (base + 1)),
   .arithmetic .div (.direct (base + 2)) (.constant 2) (.direct base),
   .arithmetic .add (.direct (base + 1)) (.constant 1) (.direct (base + 1)),
   .branch .gt (.direct base) (.constant 0) (pc + 1)]

private def DigitFrame (P : Program) (pc base : ℕ) : Prop :=
  ∀ i, 0 < i → i < 8 → P.getD (pc + i) .halt = (outDigitsCode pc base).getD i .halt

private theorem digit_cycle (P : Program) (pc base start x B : ℕ) (m : Memory)
    (loc : DigitFrame P pc base) (x0 : m base=x) (rhs : m (base + 1)=start)
    (free : start<base) (room : start+1≤B) (bound : Bounded m B) :
    ∃ out, run P ⟨pc+1, m⟩ 7 = some ⟨if 0<x/2 then pc+1 else pc+8, out⟩ ∧
      out base=(x/2:ℕ) ∧ out (base + 1)=(start+1:ℕ) ∧ out start=(x%2:ℕ) ∧
      (∀ i, (i < base ∨ base + 2 < i) → i ≠ start → out i=m i) ∧ Between P ⟨pc+1, m⟩ 7 B := by
  have cap : x≤B := by simpa [x0] using bound base
  have reduced : (x:ℤ)-2*(x/2:ℕ) = ((x%2:ℕ):ℤ) := by
    have hx : ((x%2:ℕ):ℤ)+2*(x/2:ℕ)=(x:ℤ) := by exact_mod_cast Nat.mod_add_div x 2
    omega
  push_cast at reduced
  let q := x/2
  let r := x%2
  let m1 := Function.update m (base + 2) (q:ℤ)
  let m2 := Function.update m1 (base + 2) (2*q:ℕ)
  let m3 := Function.update m2 base (r:ℤ)
  let m4 := Function.update m3 start (r:ℤ)
  let m5 := Function.update m4 base (q:ℤ)
  let m6 := Function.update m5 (base + 1) (start+1:ℕ)
  have F1 := loc 1 (by decide) (by decide)
  have F2 := loc 2 (by decide) (by decide)
  have F3 := loc 3 (by decide) (by decide)
  have F4 := loc 4 (by decide) (by decide)
  have F5 := loc 5 (by decide) (by decide)
  have F6 := loc 6 (by decide) (by decide)
  have F7 := loc 7 (by decide) (by decide)
  have quot : Int.fdiv (x:ℤ) 2 = (q:ℤ) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    exact (Int.natCast_ediv ..).symm
  have quot' : Int.fdiv (2*(q:ℤ)) 2 = q := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    omega
  have R1 : run P ⟨pc+1, m⟩ 1 = some ⟨pc+2, m1⟩ := by
    change step P ⟨pc+1, m⟩ = _
    rw [step, F1]
    simp [outDigitsCode, IntRAM.read, address, arithmetic, x0, m1, quot]
  have R2 : run P ⟨pc+1, m⟩ 2 = some ⟨pc+3, m2⟩ := by
    apply one_step R1
    rw [step, F2]
    simp [outDigitsCode, IntRAM.read, address, arithmetic, m2, m1, mul_comm]
  have R3 : run P ⟨pc+1, m⟩ 3 = some ⟨pc+4, m3⟩ := by
    apply one_step R2
    rw [step, F3]
    simp [outDigitsCode, IntRAM.read, address, arithmetic, m3, m2, m1, x0, q, r, reduced]
  have R4 : run P ⟨pc+1, m⟩ 4 = some ⟨pc+5, m4⟩ := by
    apply one_step R3
    rw [step, F4]
    simp [outDigitsCode, IntRAM.read, address, arithmetic, m4, m3, m2, m1, rhs]
  have R5 : run P ⟨pc+1, m⟩ 5 = some ⟨pc+6, m5⟩ := by
    apply one_step R4
    rw [step, F5]
    simp [outDigitsCode, IntRAM.read, address, arithmetic, m5, m4, m3, m2, quot',
      Function.update_of_ne (show base+2≠start by omega)]
  have R6 : run P ⟨pc+1, m⟩ 6 = some ⟨pc+7, m6⟩ := by
    apply one_step R5
    rw [step, F6]
    simp [outDigitsCode, IntRAM.read, address, arithmetic, m6, m5, m4, m3, m2, m1, rhs,
      Function.update_of_ne (show base+1≠start by omega)]
  have R7 : run P ⟨pc+1, m⟩ 7 = some ⟨if 0<x/2 then pc+1 else pc+8, m6⟩ := by
    apply one_step R6
    rw [step, F7]
    simp [outDigitsCode, IntRAM.read, comparison, m6, m5, q]
    split_ifs <;> omega
  have A1 : Bounded m1 B := bound_update (y:=(q:ℤ)) bound (by
    rw [Int.natAbs_natCast];exact (Nat.div_le_self x 2).trans cap)
  have A2 : Bounded m2 B := bound_update (y:=((2*q:ℕ):ℤ)) A1 (by
    rw [Int.natAbs_natCast]
    have h := (Nat.mul_div_le x 2).trans cap
    simpa [Nat.mul_comm 2, q] using h)
  have A3 : Bounded m3 B := bound_update (y:=(r:ℤ)) A2 (by
    rw [Int.natAbs_natCast]; exact (Nat.mod_le x 2).trans cap)
  have A4 : Bounded m4 B := bound_update (y:=(r:ℤ)) A3 (by
    rw [Int.natAbs_natCast]; exact (Nat.mod_le x 2).trans cap)
  have A5 : Bounded m5 B := bound_update (y:=(q:ℤ)) A4 (by
    rw [Int.natAbs_natCast];exact (Nat.div_le_self x 2).trans cap)
  have A6 : Bounded m6 B := bound_update (y:=((start+1:ℕ):ℤ)) A5 (by
    rw [Int.natAbs_natCast];exact room)
  refine ⟨m6, R7, by simp [m6, m5, q], by simp [m6], ?_, ?_, ?_⟩
  · simp [m6, m5, m4, r, Function.update_of_ne (show start≠base by omega),
      Function.update_of_ne (show start≠base+1 by omega)]
  · intro i hi hz
    simp [m6, m5, m4, m3, m2, m1, Function.update_of_ne hz,
      Function.update_of_ne (show i≠base by omega), Function.update_of_ne (show i≠base+1 by omega),
      Function.update_of_ne (show i≠base+2 by omega)]
  · intro e h v output
    interval_cases e
    · cases output; exact bound
    · rw [R1] at output; cases output; exact A1
    · rw [R2] at output; cases output; exact A2
    · rw [R3] at output; cases output; exact A3
    · rw [R4] at output; cases output; exact A4
    · rw [R5] at output; cases output; exact A5
    · rw [R6] at output; cases output; exact A6
    · rw [R7] at output; cases output; exact A6

private theorem positive_digits (x : ℕ) (xx : x ≠ 0) :
    binaryDigits x = x%2 :: Nat.digits 2 (x/2) := by
  simp only [binaryDigits, xx, if_false]
  exact Nat.digits_def' (b := 2) (by decide) (Nat.pos_of_ne_zero xx)

private theorem digits_nonempty (x : ℕ) : 0 < (binaryDigits x).length := by
  by_cases z : x=0
  · simp [binaryDigits, z]
  · rw [positive_digits x z]; simp

private theorem write_digits (P : Program) (pc base x start B : ℕ) (m : Memory)
    (loc : DigitFrame P pc base) (free : start+(binaryDigits x).length≤base)
    (room : start+(binaryDigits x).length≤B)
    (value : m base=x) (ptr : m (base + 1)=start) (bound : Bounded m B) :
    let digs := binaryDigits x
    ∃ out, run P ⟨pc+1, m⟩ (7*digs.length)=some ⟨pc+8, out⟩ ∧
      out base=0 ∧ out (base + 1)=(start+digs.length:ℕ) ∧
      (∀ i (hi : i < digs.length), out (start+i)=digs[i]) ∧
      (∀ i, (i < base ∨ base + 2 < i) → (i < start ∨ start + digs.length ≤ i) → out i=m i) ∧
      Between P ⟨pc+1, m⟩ (7*digs.length) B := by
  induction x using Nat.strong_induction_on generalizing start m with
  | h x ih =>
    let q := x/2
    have hroom : start+1≤B := by have := digits_nonempty x;omega
    obtain ⟨u, path, u0, u1, digit, frame, boundU⟩ :=
      digit_cycle P pc base start x B m loc value ptr
        (by have := digits_nonempty x; omega) hroom bound
    by_cases done : q=0
    · have repr : binaryDigits x = [x%2] := by
        by_cases zx : x=0
        · simp [zx, binaryDigits]
        · rw [positive_digits x zx]
          change x/2=0 at done
          simp [done]
      have r' : run P ⟨pc+1, m⟩ 7 = some ⟨pc+8, u⟩ := by
        simpa [q, done] using path
      dsimp only
      refine ⟨u, by simpa [repr] using r', by simpa [q, done] using u0, by simpa [repr] using u1, ?_, ?_, ?_⟩
      · intro i hi
        rw [repr] at hi
        have eq : i=0 := by simpa using hi
        subst i
        simpa [repr] using digit
      · intro i lo hi
        have endPos : start+1 ≤ i ∨ i < start := by
          simpa [repr, Or.comm] using hi
        exact frame i lo (by omega)
      · simpa [repr] using boundU
    · have xp : 0<x := by dsimp [q] at done; omega
      have qlt : q<x := Nat.div_lt_self xp (by decide)
      have repr : binaryDigits x = x%2 :: binaryDigits q := by
        rw [positive_digits x xp.ne', binaryDigits, if_neg done]
      have path' : run P ⟨pc+1, m⟩ 7 = some ⟨pc+1, u⟩ := by
        have pos : 0<x/2 := Nat.pos_of_ne_zero done
        simpa [pos] using path
      obtain ⟨out, endRun, z0, z1, digits, keep, last⟩ := ih q qlt (start+1) u (by rw [repr, List.length_cons] at free; omega)
        (by rw [repr, List.length_cons] at room; omega) u0 u1 (boundU 7 le_rfl _ path')
      have size : 7*(binaryDigits x).length=7+7*(binaryDigits q).length := by
        simp [repr, Nat.mul_succ];omega
      dsimp only
      refine ⟨out, ?_, z0, ?_, ?_, ?_, ?_⟩
      · rw [size];exact run_join path' endRun
      · simp only [repr, List.length_cons]
        exact z1.trans (congrArg Int.ofNat (by omega))
      · intro i hi
        cases i with
        | zero => simpa [repr] using (keep start (Or.inl (by have := digits_nonempty x; omega)) (Or.inl (by omega))).trans digit
        | succ i =>
          have idx : i<(binaryDigits q).length := by rw [repr, List.length_cons] at hi;omega
          rw [show start+(i+1)=start+1+i by omega]
          rw [digits i idx]
          simp [repr]
      · intro i lo hi
        rw [repr, List.length_cons] at hi
        exact (keep i lo (by omega)).trans (frame i lo (by omega))
      · rw [size];exact bound_join path' boundU last


/-- The two header cells and canonical digits for one signed value. -/
def fieldLength (z : ℤ) : ℕ :=
  2 + (binaryDigits z.natAbs).length

private theorem field_length (z : ℤ) : (serializeInteger z).length = fieldLength z := by
  simp [serializeInteger, fieldLength]
  omega

/-- The field writer sets the sign, normalizes the value, emits its digits,
and records their count. The current output address occupies `base+1`. -/
def signedCode (pc base : ℕ) : Program :=
  [.arithmetic .add (.constant 0) (.constant 0) (.indirect (base + 1)),
   .branch .ge (.direct base) (.constant 0) (pc + 4),
   .arithmetic .sub (.constant 0) (.direct base) (.direct base),
   .arithmetic .add (.constant 1) (.constant 0) (.indirect (base + 1)),
   .arithmetic .add (.direct (base + 1)) (.constant 1) (.direct (base + 3)),
   .arithmetic .add (.direct (base + 1)) (.constant 2) (.direct (base + 1))] ++
    (outDigitsCode (pc + 5) base).drop 1 ++
    [.arithmetic .sub (.direct (base + 1)) (.direct (base + 3)) (.direct (base + 2)),
     .arithmetic .sub (.direct (base + 2)) (.constant 1) (.direct (base + 2)),
     .arithmetic .add (.direct (base + 2)) (.constant 0) (.indirect (base + 3))]

private def SignedFrame (P : Program) (pc base : ℕ) : Prop :=
  ∀ i < 16, P.getD (pc+i) .halt = (signedCode pc base).getD i .halt

/-- Number of actually executed instructions writing one signed field. -/
def fieldTicks (z : ℤ) : ℕ :=
  (if z < 0 then 6 else 4) + 7 * (binaryDigits z.natAbs).length + 3

set_option maxHeartbeats 750000 in
private theorem prepare_signed (P : Program) (pc base dest B : ℕ) (z : ℤ) (m : Memory)
    (loc : SignedFrame P pc base) (value : m base = z) (point : m (base+1) = dest)
    (sep : dest + 2 ≤ base) (room : dest + 2 ≤ B) (safe : Bounded m B) :
    let time := if z < 0 then 6 else 4
    ∃ out, run P ⟨pc, m⟩ time = some ⟨pc+6, out⟩ ∧
      out base = z.natAbs ∧ out (base+1) = (dest+2:ℕ) ∧ out (base+3) = (dest+1:ℕ) ∧
      out dest = (if z < 0 then 1 else 0) ∧
      (∀ i, (i < base ∨ base + 3 < i) → i≠dest → out i=m i) ∧ Between P ⟨pc, m⟩ time B := by
  let ms := Function.update m dest (0:ℤ)
  let nv := Function.update ms base (-z)
  let nm := Function.update nv dest (1:ℤ)
  let a := if z < 0 then nm else ms
  let t := if z < 0 then 4 else 2
  have f0 : P.getD pc .halt = (signedCode pc base).getD 0 .halt := by
    simpa using loc 0 (by decide)
  have f1 := loc 1 (by decide)
  have f2 := loc 2 (by decide)
  have f3 := loc 3 (by decide)
  have f4 := loc 4 (by decide)
  have f5 := loc 5 (by decide)
  have pointS : ms (base+1) = dest := by
    simpa [ms, Function.update_of_ne (show base+1≠dest by omega)] using point
  have valueS : ms base = z := by
    simpa [ms, Function.update_of_ne (show base≠dest by omega)] using value
  have R1 : run P ⟨pc, m⟩ 1 = some ⟨pc+1, ms⟩ := by
    change step P ⟨pc, m⟩ = _
    rw [step, f0]
    simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, address, arithmetic, ms, point]
  have BS : Bounded ms B := bound_update safe (by simp)
  have path : run P ⟨pc, m⟩ t = some ⟨pc+4, a⟩ ∧ Between P ⟨pc, m⟩ t B := by
    by_cases neg : z < 0
    · have R2 : run P ⟨pc, m⟩ 2 = some ⟨pc+2, ms⟩ := by
        apply one_step R1
        rw [step, f1]
        simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, comparison, valueS, neg.not_ge]
      have R3 : run P ⟨pc, m⟩ 3 = some ⟨pc+3, nv⟩ := by
        apply one_step R2
        rw [step, f2]
        simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, arithmetic, address, nv, valueS]
      have R4 : run P ⟨pc, m⟩ 4 = some ⟨pc+4, nm⟩ := by
        apply one_step R3
        rw [step, f3]
        simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, arithmetic, address, nm, nv, pointS,
          Function.update_of_ne (show base+1≠base by omega)]
      have BN : Bounded nv B := bound_update BS (by simpa [value] using safe base)
      have BA : Bounded nm B := bound_update BN (by norm_num; omega)
      simp only [a, t, neg, if_true]
      refine ⟨R4, ?_⟩
      intro e he w hp
      interval_cases e
      · cases hp; exact safe
      · rw [R1] at hp; cases hp; exact BS
      · rw [R2] at hp; cases hp; exact BS
      · rw [R3] at hp; cases hp; exact BN
      · rw [R4] at hp; cases hp; exact BA
    · have R2 : run P ⟨pc, m⟩ 2 = some ⟨pc+4, ms⟩ := by
        apply one_step R1
        rw [step, f1]
        simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, comparison, valueS, Int.le_of_not_gt neg]
      simp only [a, t, neg, if_false]
      refine ⟨R2, ?_⟩
      intro e he w hp
      interval_cases e
      · cases hp; exact safe
      · rw [R1] at hp; cases hp; exact BS
      · rw [R2] at hp; cases hp; exact BS
  have av : a base = (z.natAbs : ℤ) := by
    by_cases neg : z < 0
    · rw [Int.ofNat_natAbs_of_nonpos neg.le]
      simp [a, nm, nv, neg, Function.update_of_ne (show base≠dest by omega)]
    · rw [Int.ofNat_natAbs_of_nonneg (Int.le_of_not_gt neg)]
      simpa [a, neg] using valueS
  have ap : a (base+1) = dest := by
    by_cases neg : z < 0 <;>
      simp [a, nm, nv, neg, pointS, Function.update_of_ne (show base+1≠dest by omega),
        Function.update_of_ne (show base+1≠base by omega)]
  have sign : a dest = (if z<0 then 1 else 0) := by
    by_cases neg : z < 0 <;> simp [a, nm, ms, neg]
  have frozen (i : ℕ) (hi : i < base ∨ base + 3 < i) (ne : i≠dest) : a i = m i := by
    by_cases neg : z < 0 <;>
      simp [a, ms, nm, nv, neg, Function.update_of_ne ne, Function.update_of_ne (show i≠base by omega)]
  let a1 := Function.update a (base+3) (dest+1:ℕ)
  let a2 := Function.update a1 (base+1) (dest+2:ℕ)
  have Q1 : run P ⟨pc+4, a⟩ 1 = some ⟨pc+5, a1⟩ := by
    change step P ⟨pc+4, a⟩ = _
    rw [step, f4]
    simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, arithmetic, address, a1, ap]
  have Q2 : run P ⟨pc+4, a⟩ 2 = some ⟨pc+6, a2⟩ := by
    apply one_step Q1
    rw [step, f5]
    simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, arithmetic, address, a2, a1, ap,
      Function.update_of_ne (show base+1≠base+3 by omega)]
  have Ab : Bounded a B := path.2 t le_rfl _ path.1
  have B1 : Bounded a1 B := bound_update Ab (by simp; omega)
  have B2 : Bounded a2 B := bound_update B1 (by simp; omega)
  have suffix : Between P ⟨pc+4, a⟩ 2 B := by
    intro e he w hp
    interval_cases e
    · cases hp; exact Ab
    · rw [Q1] at hp; cases hp; exact B1
    · rw [Q2] at hp; cases hp; exact B2
  have join : (if z < 0 then 6 else 4) = t + 2 := by
    by_cases neg : z < 0 <;> simp [t, neg]
  dsimp only
  rw [join]
  refine ⟨a2, run_join path.1 Q2, ?_, by simp [a2], ?_, ?_, ?_, bound_join path.1 path.2 suffix⟩
  · simp [a2, a1, av]
  · simp [a2, a1, Function.update_of_ne (show base+3≠base+1 by omega)]
  · simp [a2, a1, sign, Function.update_of_ne (show dest≠base+1 by omega),
      Function.update_of_ne (show dest≠base+3 by omega)]
  · intro i hi ne
    simp [a2, a1, frozen i hi ne, Function.update_of_ne (show i≠base+1 by omega),
      Function.update_of_ne (show i≠base+3 by omega)]

set_option maxHeartbeats 750000 in
private theorem finish_signed (P : Program) (pc base dest len B : ℕ) (m : Memory)
    (loc : SignedFrame P pc base) (point : m (base+1) = (dest+2+len:ℕ))
    (save : m (base+3) = (dest+1:ℕ)) (sep : dest+2+len ≤ base)
    (room : dest+2+len ≤ B) (safe : Bounded m B) :
    ∃ out, run P ⟨pc+13, m⟩ 3 = some ⟨pc+16, out⟩ ∧
      out (dest+1) = len ∧ out (base+1) = (dest+2+len:ℕ) ∧
      (∀ i, i≠base+2 → i≠dest+1 → out i=m i) ∧ Between P ⟨pc+13, m⟩ 3 B := by
  let u := Function.update m (base+2) (len+1:ℕ)
  let v := Function.update u (base+2) (len:ℤ)
  let w := Function.update v (dest+1) (len:ℤ)
  have R1 : run P ⟨pc+13, m⟩ 1 = some ⟨pc+14, u⟩ := by
    change step P ⟨pc+13, m⟩ = _
    rw [step, loc 13 (by decide)]
    simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, arithmetic, address, u, point, save]
    congr 1
    omega
  have R2 : run P ⟨pc+13, m⟩ 2 = some ⟨pc+15, v⟩ := by
    apply one_step R1
    rw [step, loc 14 (by decide)]
    simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, arithmetic, address, u, v]
  have R3 : run P ⟨pc+13, m⟩ 3 = some ⟨pc+16, w⟩ := by
    apply one_step R2
    rw [step, loc 15 (by decide)]
    simp [signedCode, outDigitsCode, ANTLocal.IntRAM.read, arithmetic, address, v, w, save,
      Function.update_of_ne (show base+3≠base+2 by omega), u, show 0 ≤ (dest:ℤ)+1 by omega]
  have B1 : Bounded u B := bound_update safe (by simp; omega)
  have B2 : Bounded v B := bound_update B1 (by simp; omega)
  have B3 : Bounded w B := bound_update B2 (by simp; omega)
  refine ⟨w, R3, by simp [w], ?_, ?_, ?_⟩
  · simp [w, v, u, point, Function.update_of_ne (show base+1≠dest+1 by omega),
      Function.update_of_ne (show base+1≠base+2 by omega)]
  · intro i hi ne
    simp [w, v, u, Function.update_of_ne hi, Function.update_of_ne ne]
  · intro e he s h
    interval_cases e
    · cases h; exact safe
    · rw [R1] at h; cases h; exact B1
    · rw [R2] at h; cases h; exact B2
    · rw [R3] at h; cases h; exact B3

/-- Actual serialization of one signed integer into a caller-assigned
output slice. Work registers begin at `base` above the whole slice. -/
theorem signed_field (P : Program) (pc base dest B : ℕ) (z : ℤ) (m : Memory)
    (loc : ∀ i < 16, P.getD (pc+i) .halt = (signedCode pc base).getD i .halt)
    (value : m base = z) (point : m (base+1) = dest)
    (sep : dest + fieldLength z ≤ base) (room : dest + fieldLength z ≤ B)
    (safe : ∀ i, (m i).natAbs ≤ B) :
    ∃ out, run P ⟨pc, m⟩ (fieldTicks z) = some ⟨pc+16, out⟩ ∧
      out (base+1) = (dest + fieldLength z : ℕ) ∧
      (∀ i < fieldLength z, out (dest+i) = (serializeInteger z).getD i 0) ∧
      (∀ i, (i < base ∨ base + 3 < i) → (i < dest ∨ dest + fieldLength z ≤ i) → out i=m i) ∧
      ∀ e ≤ fieldTicks z, ∀ v, run P ⟨pc, m⟩ e = some v →
        ∀ j, (v.memory j).natAbs ≤ B := by
  let t := if z<0 then 6 else 4
  let len := (binaryDigits z.natAbs).length
  have sep' : dest+2+len ≤ base := by simpa only [fieldLength, Nat.add_assoc] using sep
  have room' : dest+2+len ≤ B := by simpa only [fieldLength, Nat.add_assoc] using room
  obtain ⟨a, ha, av, ap, al, sgn, ak, ab⟩ :=
    prepare_signed P pc base dest B z m loc value point (by omega) (by omega) safe
  change run P ⟨pc, m⟩ t = _ at ha
  have digitLoc : DigitFrame P (pc+5) base := by
    intro i hi hj
    interval_cases i
    · exact loc 6 (by decide)
    · exact loc 7 (by decide)
    · exact loc 8 (by decide)
    · exact loc 9 (by decide)
    · exact loc 10 (by decide)
    · exact loc 11 (by decide)
    · exact loc 12 (by decide)
  obtain ⟨v, hv, _, vp, vd, vk, vb⟩ :=
    write_digits P (pc+5) base z.natAbs (dest+2) B a digitLoc sep' room' av ap (ab t le_rfl _ ha)
  have vkeep : v (base+3) = (dest+1:ℕ) :=
    (vk (base+3) (Or.inr (by omega)) (Or.inr (by omega))).trans al
  obtain ⟨out, ho, ol, op, ok, ob⟩ :=
    finish_signed P pc base dest len B v loc vp vkeep sep' room' (vb (7*len) le_rfl _ hv)
  refine ⟨out, run_join (run_join ha hv) ho, by simpa [fieldLength, Nat.add_assoc] using op, ?_, ?_,
    bound_join (run_join ha hv) (bound_join ha ab vb) ob⟩
  · intro i hi
    cases i with
    | zero =>
      rw [Nat.add_zero, ok _ (by omega) (by omega), vk _ (Or.inl (by omega)) (Or.inl (by omega)), sgn]
      simp [serializeInteger]
    | succ i =>
      cases i with
      | zero => simpa [serializeInteger, len] using ol
      | succ i =>
        have small : i < len := by unfold fieldLength at hi; omega
        rw [show dest+(i+1+1)=dest+2+i by omega, ok _ (by omega) (by omega), vd i small]
        simp [serializeInteger, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small]
  · intro i hi range
    rw [ok _ (by omega) (by unfold fieldLength at range; omega), vk _ (by omega)
      (by unfold fieldLength at range; omega), ak _ hi (by unfold fieldLength at range; omega)]

/-- The five instructions preserve the Bézout coefficients in the work bank
before writing the list count and the three signed fields. -/
def beginTriple (base : ℕ) : Program :=
  [.arithmetic .add (.direct 2) (.constant 0) (.direct (base+4)),
   .arithmetic .add (.direct 4) (.constant 0) (.direct (base+5)),
   .arithmetic .add (.direct 0) (.constant 0) (.direct base),
   .arithmetic .add (.constant 1) (.constant 0) (.direct (base+1)),
   .arithmetic .add (.constant 3) (.constant 0) (.direct 0)]

/-- The actual EEA followed by a canonical serialization of its Bézout triple. -/
def machine (base : ℕ) : Program :=
  ScalarExtendedEuclid.code 0 ++ beginTriple base ++ signedCode 20 base ++
    [.arithmetic .add (.direct (base+4)) (.constant 0) (.direct base)] ++ signedCode 37 base ++
    [.arithmetic .add (.direct (base+5)) (.constant 0) (.direct base)] ++ signedCode 54 base ++ [.halt]

private theorem begin_triple (base B : ℕ) (m : Memory)
    (room : 6 ≤ base) (safe : Bounded m B) (plenty : 3 ≤ B) :
    ∃ out, run (machine base) ⟨15, m⟩ 5 = some ⟨20, out⟩ ∧
      out base = m 0 ∧ out (base+4) = m 2 ∧ out (base+5) = m 4 ∧
      out (base+1) = 1 ∧ out 0 = 3 ∧ Between (machine base) ⟨15, m⟩ 5 B := by
  let u := Function.update m (base+4) (m 2)
  let v := Function.update u (base+5) (m 4)
  let w := Function.update v base (m 0)
  let j := Function.update w (base+1) 1
  let k := Function.update j 0 3
  have at15 : (machine base).getD 15 .halt =
      .arithmetic .add (.direct 2) (.constant 0) (.direct (base+4)) := rfl
  have at16 : (machine base).getD 16 .halt =
      .arithmetic .add (.direct 4) (.constant 0) (.direct (base+5)) := rfl
  have at17 : (machine base).getD 17 .halt =
      .arithmetic .add (.direct 0) (.constant 0) (.direct base) := rfl
  have at18 : (machine base).getD 18 .halt =
      .arithmetic .add (.constant 1) (.constant 0) (.direct (base+1)) := rfl
  have at19 : (machine base).getD 19 .halt =
      .arithmetic .add (.constant 3) (.constant 0) (.direct 0) := rfl
  have R1 : run (machine base) ⟨15, m⟩ 1 = some ⟨16, u⟩ := by
    change step (machine base) ⟨15, m⟩ = _
    rw [step, at15]
    simp [ANTLocal.IntRAM.read, arithmetic, address, u]
  have R2 : run (machine base) ⟨15, m⟩ 2 = some ⟨17, v⟩ := by
    apply one_step R1
    rw [step, at16]
    simp [ANTLocal.IntRAM.read, arithmetic, address, u, v,
      Function.update_of_ne (show 4 ≠ base+4 by omega)]
  have R3 : run (machine base) ⟨15, m⟩ 3 = some ⟨18, w⟩ := by
    apply one_step R2
    rw [step, at17]
    simp [ANTLocal.IntRAM.read, arithmetic, address, u, v, w,
      Function.update_of_ne (show 0 ≠ base+4 by omega),
      Function.update_of_ne (show 0 ≠ base+5 by omega)]
  have R4 : run (machine base) ⟨15, m⟩ 4 = some ⟨19, j⟩ := by
    apply one_step R3
    rw [step, at18]
    simp [ANTLocal.IntRAM.read, arithmetic, address, j]
  have R5 : run (machine base) ⟨15, m⟩ 5 = some ⟨20, k⟩ := by
    apply one_step R4
    rw [step, at19]
    simp [ANTLocal.IntRAM.read, arithmetic, address, k]
  have Bu : Bounded u B := bound_update safe (safe 2)
  have Bv : Bounded v B := bound_update Bu (safe 4)
  have Bw : Bounded w B := bound_update Bv (safe 0)
  have Bj : Bounded j B := bound_update Bw (by norm_num; omega)
  have Bk : Bounded k B := bound_update Bj (by simpa using plenty)
  refine ⟨k, R5, ?_, ?_, ?_, ?_, by simp [k], ?_⟩
  · simp [k, j, w, Function.update_of_ne (show base≠0 by omega),
      Function.update_of_ne (show base≠base+1 by omega)]
  · simp [k, j, w, v, u, Function.update_of_ne (show base+4≠0 by omega),
      Function.update_of_ne (show base+4≠base+1 by omega),
      Function.update_of_ne (show base+4≠base by omega),
      Function.update_of_ne (show base+4≠base+5 by omega)]
  · simp [k, j, w, v, Function.update_of_ne (show base+5≠0 by omega),
      Function.update_of_ne (show base+5≠base+1 by omega),
      Function.update_of_ne (show base+5≠base by omega)]
  · simp [k, j, Function.update_of_ne (show base+1≠0 by omega)]
  · intro e he z path
    interval_cases e
    · cases path; exact safe
    · rw [R1] at path; cases path; exact Bu
    · rw [R2] at path; cases path; exact Bv
    · rw [R3] at path; cases path; exact Bw
    · rw [R4] at path; cases path; exact Bj
    · rw [R5] at path; cases path; exact Bk

private theorem load_field (base pc src B : ℕ) (m : Memory) (z : ℤ)
    (fetch : (machine base).getD pc .halt = .arithmetic .add (.direct src) (.constant 0) (.direct base))
    (value : m src = z) (safe : Bounded m B) :
    let out := Function.update m base z
    run (machine base) ⟨pc, m⟩ 1 = some ⟨pc+1, out⟩ ∧
      Between (machine base) ⟨pc, m⟩ 1 B := by
  let out := Function.update m base z
  have path : run (machine base) ⟨pc, m⟩ 1 = some ⟨pc+1, out⟩ := by
    change step (machine base) ⟨pc, m⟩ = _
    rw [step, fetch]
    simp [ANTLocal.IntRAM.read, arithmetic, address, out, value]
  have final : Bounded out B := bound_update safe (by simpa [value] using safe src)
  refine ⟨path, ?_⟩
  intro e he v route
  interval_cases e
  · cases route; exact safe
  · rw [path] at route; cases route; exact final

private theorem getD_append_left (xs ys : List ℤ) (i : ℕ) (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]

private theorem getD_append_right (xs ys : List ℤ) (i : ℕ) (hi : i < ys.length) :
    (xs ++ ys).getD (xs.length+i) 0 = ys.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi]

/-- Exact number of instructions from the final Euclidean row to completed
serialization of the count and three canonical signed integer fields. -/
def outputTicks (r : Euclid.Row) : ℕ :=
  ((5 + fieldTicks r.r) + 1 + fieldTicks r.s) + 1 + fieldTicks r.t

set_option maxHeartbeats 1000000 in
private theorem serialize_row (base B : ℕ) (r : Euclid.Row) (m : Memory)
    (valueG : m 0 = r.r) (valueS : m 2 = r.s) (valueT : m 4 = r.t)
    (room : (serialize [(r.r:ℤ), r.s, r.t]).length ≤ base) (cap : base ≤ B)
    (safe : Bounded m B) :
    ∃ out, run (machine base) ⟨15, m⟩ (outputTicks r) = some ⟨70, out⟩ ∧
      outputMatches out [(r.r:ℤ), r.s, r.t] ∧ Between (machine base) ⟨15, m⟩ (outputTicks r) B := by
  let g : ℤ := r.r
  let u := r.s
  let v := r.t
  let fieldG := serializeInteger g
  let fieldU := serializeInteger u
  let fieldV := serializeInteger v
  let nextU := 1 + fieldLength g
  let nextV := nextU + fieldLength u
  let endPtr := nextV + fieldLength v
  have stream : serialize [g, u, v] = 3 :: (fieldG ++ (fieldU ++ fieldV)) := by
    simp [serialize, fieldG, fieldU, fieldV]
  have fieldSizes : fieldG.length = fieldLength g ∧ fieldU.length = fieldLength u ∧
      fieldV.length = fieldLength v := ⟨field_length g, field_length u, field_length v⟩
  have ceiling : endPtr ≤ base := by
    rw [stream, List.length_cons, List.length_append, List.length_append, fieldSizes.1,
      fieldSizes.2.1, fieldSizes.2.2] at room
    dsimp [endPtr, nextV, nextU]
    omega
  have enough : 6 ≤ base := by
    unfold endPtr nextV nextU fieldLength at ceiling
    omega
  have P20 : SignedFrame (machine base) 20 base := by
    intro i hi
    interval_cases i <;> rfl
  have P37 : SignedFrame (machine base) 37 base := by
    intro i hi
    interval_cases i <;> rfl
  have P54 : SignedFrame (machine base) 54 base := by
    intro i hi
    interval_cases i <;> rfl
  obtain ⟨p, Rp, pg, pu, pv, pp, p0, Bp⟩ := begin_triple base B m enough safe (by omega)
  obtain ⟨a, Ra, ap, aWrite, aKeep, Ba⟩ := signed_field (machine base) 20 base 1 B g p P20
    (pg.trans valueG) pp (by dsimp [endPtr, nextV, nextU] at ceiling; omega)
    (by dsimp [endPtr, nextV, nextU] at ceiling; omega) (Bp 5 le_rfl _ Rp)
  let a' := Function.update a base u
  have Usave : a (base+4) = u := by
    rw [aKeep _ (Or.inr (by omega)) (Or.inr (by dsimp [endPtr, nextV, nextU] at ceiling; omega)), pu]
    exact valueS
  obtain ⟨Rl, Bl⟩ := load_field base 36 (base+4) B a u rfl Usave (Ba _ le_rfl _ Ra)
  obtain ⟨b, Rb, bp, bWrite, bKeep, Bb⟩ := signed_field (machine base) 37 base nextU B u a' P37
    (by simp [a']) (by simpa [a', nextU, Function.update_of_ne (show base+1≠base by omega)] using ap)
    (by dsimp [endPtr, nextV] at ceiling; omega) (by dsimp [endPtr, nextV] at ceiling; omega)
    (Bl _ le_rfl _ Rl)
  let b' := Function.update b base v
  have Vsave : b (base+5) = v := by
    rw [bKeep _ (Or.inr (by omega)) (Or.inr (by dsimp [endPtr, nextV] at ceiling; omega)),
      show a' (base+5) = a (base+5) by simp [a', Function.update_of_ne (show base+5≠base by omega)],
      aKeep _ (Or.inr (by omega)) (Or.inr (by dsimp [endPtr, nextV, nextU] at ceiling; omega)), pv]
    exact valueT
  obtain ⟨Rq, Bq⟩ := load_field base 53 (base+5) B b v rfl Vsave (Bb _ le_rfl _ Rb)
  obtain ⟨c, Rc, _, cWrite, cKeep, Bc⟩ := signed_field (machine base) 54 base nextV B v b' P54
    (by simp [b']) (by simpa [b', Function.update_of_ne (show base+1≠base by omega), nextV] using bp)
    ceiling (ceiling.trans cap) (Bq _ le_rfl _ Rq)
  have pathA := run_join Rp Ra
  have boundA := bound_join Rp Bp Ba
  have pathAl := run_join pathA Rl
  have boundAl := bound_join pathA boundA Bl
  have pathB := run_join pathAl Rb
  have boundB := bound_join pathAl boundAl Bb
  have pathBq := run_join pathB Rq
  have boundBq := bound_join pathB boundB Bq
  refine ⟨c, run_join pathBq Rc, ?_, bound_join pathBq boundBq Bc⟩
  have highC (i : ℕ) (hi : i < nextV) : c i = b i := by
    rw [cKeep _ (Or.inl (by dsimp [endPtr] at ceiling; omega)) (Or.inl hi)]
    simp [b', Function.update_of_ne (show i≠base by dsimp [endPtr] at ceiling; omega)]
  have highB (i : ℕ) (hi : i < nextU) : b i = a i := by
    rw [bKeep _ (Or.inl (by dsimp [endPtr, nextV] at ceiling; omega)) (Or.inl hi)]
    simp [a', Function.update_of_ne (show i≠base by dsimp [endPtr, nextV] at ceiling; omega)]
  intro i hi
  rw [stream] at hi ⊢
  cases i with
  | zero =>
    rw [highC 0 (by dsimp [nextV, nextU];omega), highB 0 (by dsimp [nextU];omega),
      aKeep _ (Or.inl (by omega)) (Or.inl (by decide)), p0]
    rfl
  | succ i =>
    change c (i+1) = (fieldG ++ (fieldU ++ fieldV)).getD i 0
    by_cases first : i < fieldLength g
    · rw [highC _ (by dsimp [nextV, nextU];omega), highB _ (by dsimp [nextU];omega),
        show i+1=1+i by omega, aWrite i first, getD_append_left _ _ _ (by simpa [fieldSizes.1] using first)]
    · let j := i - fieldLength g
      have hei : i = fieldLength g + j := by dsimp [j]; omega
      have firstSkip : (fieldG ++ (fieldU ++ fieldV)).getD i 0 = (fieldU++fieldV).getD j 0 := by
        have inside : j < (fieldU++fieldV).length := by
          simp only [List.length_cons, List.length_append, fieldSizes.1] at hi ⊢
          omega
        rw [hei, ← fieldSizes.1, getD_append_right _ _ _ inside]
      rw [firstSkip]
      by_cases second : j < fieldLength u
      · rw [highC _ (by dsimp [nextV, nextU];omega), show i+1=nextU+j by dsimp [nextU];omega,
          bWrite j second, getD_append_left _ _ _ (by simpa [fieldSizes.2.1] using second)]
      · let k := j - fieldLength u
        have heJ : j = fieldLength u + k := by dsimp [k];omega
        have inside : k < fieldLength v := by
          simp only [List.length_cons, List.length_append, fieldSizes.1, fieldSizes.2.1, fieldSizes.2.2] at hi
          omega
        rw [show i+1=nextV+k by dsimp [nextV, nextU];omega, cWrite k inside,
          heJ, ← fieldSizes.2.1, getD_append_right _ _ _ (by simpa [fieldSizes.2.2] using inside)]

/-- From the two actual scalar Euclidean input rows, execute the Euclidean
loop, serialize its last positive row as a canonical signed Bézout triple,
and halt. The scratch bank must lie beyond the output. At every elapsed
instruction, all register magnitudes fit the stated scalar capacity. -/
theorem certified_bezout_output (base a b B : ℕ) (m : Memory) (order : b ≤ a)
    (capacity : (max 1 a) * (max 1 a) ≤ B)
    (input : ScalarExtendedEuclid.StateRows m ⟨a, 1, 0⟩ ⟨b, 0, 1⟩)
    (safe : ∀ i, (m i).natAbs ≤ B)
    (room : let r := Euclid.result a b; (serialize [(r.r:ℤ), r.s, r.t]).length ≤ base)
    (cap : base ≤ B) :
    let r := Euclid.result a b
    let time := (15 * Euclid.divisions a b + 1) + outputTicks r
    ∃ out, run (machine base) ⟨0, m⟩ time = some ⟨70, out⟩ ∧
      step (machine base) ⟨70, out⟩ = none ∧
      outputMatches out [(r.r:ℤ), r.s, r.t] ∧
      ∀ elapsed ≤ time, ∀ w, run (machine base) ⟨0, m⟩ elapsed = some w →
        ∀ i, (w.memory i).natAbs ≤ B := by
  dsimp only
  have core : ∀ i < (ScalarExtendedEuclid.code 0).length,
      (machine base).getD (0+i) .halt = (ScalarExtendedEuclid.code 0).getD i .halt := by
    intro i hi
    change i < 15 at hi
    interval_cases i <;> rfl
  obtain ⟨v, _, path, rows, _, _, _, _, bounds⟩ :=
    ScalarExtendedEuclid.executes (machine base) 0 a b B m core order capacity input safe
  obtain ⟨out, after, serializeOk, remaining⟩ := serialize_row base B (Euclid.result a b) v
    rows.prevR rows.prevS rows.prevT room cap (bounds _ le_rfl _ path)
  exact ⟨out, run_join path after, rfl, serializeOk, bound_join path bounds remaining⟩

private theorem digit_width (a : ℕ) : (binaryDigits a).length = max 1 a.size := by
  by_cases h : a = 0
  · simp [h, binaryDigits]
  · have w : 1 ≤ a.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    simp [binaryDigits, h, Nat.digits_two_eq_bits, Nat.size_eq_bits_len, max_eq_right w]

private theorem result_mem (a b : ℕ) : Euclid.result a b ∈ Euclid.trace a b := by
  obtain ⟨tail, h⟩ := ScalarExtendedEuclid.traceHeads a b
  have n : 2 ≤ (Euclid.trace a b).length := by simp [h]
  unfold Euclid.result Euclid.row Euclid.divisions
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- The scalar EEA and output writer use linear instruction count in the
larger operand width. The entire encoded triple fits the displayed prefix. -/
theorem bezout_output_time_and_width (a b : ℕ) (order : b ≤ a) :
    let r := Euclid.result a b
    let w := bitLength (a:ℤ)
    (serialize [(r.r:ℤ), r.s, r.t]).length ≤ 7+3*w ∧
      (15 * Euclid.divisions a b + 1) + outputTicks r + 1 ≤ 51*w+51 := by
  let r := Euclid.result a b
  let w := bitLength (a:ℤ)
  have H := euclid_trace_row_bounds a b order r (result_mem a b)
  have has : (max 1 a).size ≤ max 1 a.size := by
    by_cases h : a = 0
    · subst a
      decide
    · rw [max_eq_right (by omega : 1 ≤ a)]
      exact le_max_right _ _
  have small (z : ℤ) (hz : z.natAbs ≤ max 1 a) : (binaryDigits z.natAbs).length ≤ w := by
    rw [digit_width]
    dsimp [w, bitLength]
    exact max_le (le_max_left _ _) ((Nat.size_le_size hz).trans has)
  have g := small (r.r:ℤ) (by simpa using H.1.trans (le_max_right 1 a))
  have s := small r.s (H.2.1.trans (max_le_max le_rfl order))
  have t := small r.t H.2.2
  have hB : b.size ≤ w := by
    change b.size ≤ max 1 (Int.natAbs (a:ℤ)).size
    rw [Int.natAbs_natCast]
    exact (Nat.size_le_size order).trans (le_max_right 1 a.size)
  have loop := ScalarExtendedEuclid.instruction_count_le a b order
  have write (z : ℤ) (h : (binaryDigits z.natAbs).length ≤ w) : fieldTicks z ≤ 9+7*w := by
    unfold fieldTicks
    split_ifs <;> omega
  have ws := write _ s
  have wt := write _ t
  have wg := write (r.r:ℤ) g
  change (serialize [(r.r:ℤ), r.s, r.t]).length ≤ 7+3*w ∧
    (15 * Euclid.divisions a b + 1) + outputTicks r + 1 ≤ 51*w+51
  constructor
  · simp only [serialize, List.length_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, field_length, fieldLength]
    omega
  · unfold outputTicks
    omega


/-- Relocate the control addresses of a RAM instruction. The addressed memory
and arithmetic operation are unchanged. -/
def shiftInstruction (offset : ℕ) : Instruction → Instruction
  | .branch cmp lhs rhs pc => .branch cmp lhs rhs (offset + pc)
  | ins => ins

private def shiftState (offset : ℕ) (s : State) : State :=
  ⟨offset + s.pc, s.memory⟩

private theorem getD_after_prefix (front last : Program) (i : ℕ) :
    (front ++ last).getD (front.length+i) .halt = last.getD i .halt := by
  induction front with
  | nil => simp
  | cons ins front ih =>
    rw [show (ins::front).length+i = (front.length+i)+1 by simp; omega]
    exact ih

private theorem shifted_fetch (front block : Program) (i : ℕ) :
    (front ++ block.map (shiftInstruction front.length)).getD (front.length+i) .halt =
      shiftInstruction front.length (block.getD i .halt) := by
  rw [getD_after_prefix]
  change (block.map (shiftInstruction front.length)).getD i (shiftInstruction front.length .halt) = _
  rw [List.getD_map]

private theorem shift_step (front block : Program) (s : State) :
    step (front ++ block.map (shiftInstruction front.length)) (shiftState front.length s) =
      (step block s).map (shiftState front.length) := by
  unfold step
  rw [show (shiftState front.length s).pc = front.length+s.pc by rfl, shifted_fetch]
  cases block.getD s.pc .halt with
  | halt => rfl
  | arithmetic op a b dest =>
    change _ = _
    cases ha : read s.memory a <;> cases hb : read s.memory b <;>
      simp [shiftInstruction, shiftState, ha, hb, Option.bind_eq_bind, Nat.add_assoc]
  | branch op a b pc =>
    cases ha : read s.memory a <;> cases hb : read s.memory b <;>
      simp [shiftInstruction, shiftState, ha, hb, Option.bind_eq_bind, Nat.add_assoc]
    case some.some x y =>
      cases h : comparison op x y <;> simp [h, shiftState, Nat.add_assoc]

private theorem shift_run (front block : Program) (s : State) (ticks : ℕ) :
    run (front ++ block.map (shiftInstruction front.length)) (shiftState front.length s) ticks =
      (run block s ticks).map (shiftState front.length) := by
  induction ticks with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, run]
    cases h : run block s t <;> simp [h, shift_step]

open ANT.Ch4.ScalarEuclid (divisorInitialization scalarDecoder canonical_divisor_initialization decode_scalar_run)

private def readInputs : Program :=
  divisorInitialization ++
    [.arithmetic .add (.direct 1) (.constant 0) (.direct 6),
     .arithmetic .add (.constant 0) (.constant 0) (.direct 1),
     .arithmetic .add (.constant 259) (.constant 0) (.direct 5),
     .arithmetic .add (.direct 258) (.direct 5) (.direct 4)] ++
    scalarDecoder 23 ++
    [.arithmetic .add (.direct 1) (.constant 0) (.direct 0),
     .arithmetic .add (.direct 6) (.constant 0) (.direct 1),
     .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
     .arithmetic .add (.constant 0) (.constant 0) (.direct 3),
     .arithmetic .add (.constant 0) (.constant 0) (.direct 4),
     .arithmetic .add (.constant 1) (.constant 0) (.direct 5)]

/-- Decode the two bounded scalars, execute extended Euclid, and serialize the
gcd and its signed Bézout coefficients in the textbook's canonical format. -/
def canonicalMachine (base : ℕ) : Program :=
  (divisorInitialization ++
    [.arithmetic .add (.direct 1) (.constant 0) (.direct 6),
     .arithmetic .add (.constant 0) (.constant 0) (.direct 1),
     .arithmetic .add (.constant 259) (.constant 0) (.direct 5),
     .arithmetic .add (.direct 258) (.direct 5) (.direct 4)] ++
    scalarDecoder 23 ++
    [.arithmetic .add (.direct 1) (.constant 0) (.direct 0),
     .arithmetic .add (.direct 6) (.constant 0) (.direct 1),
     .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
     .arithmetic .add (.constant 0) (.constant 0) (.direct 3),
     .arithmetic .add (.constant 0) (.constant 0) (.direct 4),
     .arithmetic .add (.constant 1) (.constant 0) (.direct 5)]) ++
    (machine base).map (shiftInstruction 34)

private theorem canonical_decomposition (base : ℕ) :
    canonicalMachine base = readInputs ++ (machine base).map (shiftInstruction readInputs.length) := rfl

private theorem load_input (base a b B : ℕ)
    (order : b ≤ a) (cap : a ≤ B) (mb : 4096 * ((serialize [(a:ℤ), (b:ℤ)]).length+1) ≤ B) :
    let args : List ℤ := [(a:ℤ), (b:ℤ)]
    let n := (serialize args).length
    let t := (4+(5*(n-2)+1))+5+(5*(binaryDigits b).length+1)
    let ticks := ((t+4)+(5*(binaryDigits a).length+1))+6
    ∃ out, run (canonicalMachine base) ⟨0, inputMemory args⟩ ticks = some ⟨34, out⟩ ∧
      ScalarExtendedEuclid.StateRows out ⟨a, 1, 0⟩ ⟨b, 0, 1⟩ ∧
      Between (canonicalMachine base) ⟨0, inputMemory args⟩ ticks B := by
  let P := canonicalMachine base
  let args : List ℤ := [(a:ℤ), (b:ℤ)]
  let xs := binaryDigits a
  let n := (serialize args).length
  let t := (4+(5*(n-2)+1))+5+(5*(binaryDigits b).length+1)
  have init : ∀ i < 19, P.getD i .halt = divisorInitialization.getD i .halt := by
    intro i hi
    interval_cases i <;> rfl
  obtain ⟨m, R, readB, wa, copy, limit⟩ :=
    canonical_divisor_initialization P a b B init (order.trans cap) mb
  have initial := limit t le_rfl _ R
  have sizes : n = xs.length + (binaryDigits b).length + 5 := by
    simp [n, args, xs, serialize, serializeInteger]
    omega
  let m1 := Function.update m 6 (b:ℤ)
  let m2 := Function.update m1 1 (0:ℤ)
  let m3 := Function.update m2 5 (259:ℤ)
  let m4 := Function.update m3 4 ((259 + xs.length:ℕ):ℤ)
  have R1 : run P ⟨19, m⟩ 1 = some ⟨20, m1⟩ := by
    change step P ⟨19, m⟩ = _
    rw [step, show P.getD 19 .halt = .arithmetic .add (.direct 1) (.constant 0) (.direct 6) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, m1, readB]
  have R2 : run P ⟨19, m⟩ 2 = some ⟨21, m2⟩ := by
    apply one_step R1
    rw [step, show P.getD 20 .halt = .arithmetic .add (.constant 0) (.constant 0) (.direct 1) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, m2]
  have R3 : run P ⟨19, m⟩ 3 = some ⟨22, m3⟩ := by
    apply one_step R2
    rw [step, show P.getD 21 .halt = .arithmetic .add (.constant 259) (.constant 0) (.direct 5) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, m3]
  have R4 : run P ⟨19, m⟩ 4 = some ⟨23, m4⟩ := by
    apply one_step R3
    rw [step, show P.getD 22 .halt = .arithmetic .add (.direct 258) (.direct 5) (.direct 4) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, m4, m3, m2, m1, wa, xs, add_comm]
  have B1 : Bounded m1 B := bound_update initial (by simpa using order.trans cap)
  have B2 : Bounded m2 B := bound_update B1 (by simp)
  have B3 : Bounded m3 B := bound_update B2 (by change 4096*(n+1)≤B at mb; simp; omega)
  have B4 : Bounded m4 B := bound_update B3 (by change 4096*(n+1)≤B at mb; simp; omega)
  have through : Between P ⟨19, m⟩ 4 B := by
    intro e he u path
    interval_cases e
    · cases path; exact initial
    · rw [R1] at path; cases path; exact B1
    · rw [R2] at path; cases path; exact B2
    · rw [R3] at path; cases path; exact B3
    · rw [R4] at path; cases path; exact B4
  have named : ∀ i < 5, P.getD (23+i) .halt = (scalarDecoder 23).getD i .halt := by
    intro i hi
    interval_cases i <;> rfl
  have original : serialize args = (2:ℤ)::0::(xs.length:ℤ)::
      (xs.map Int.ofNat ++ serializeInteger b) := by
    simp [args, xs, serialize, serializeInteger]
  have atCells (i : ℕ) (hi : i < xs.length) : m4 (259+i) = xs[i] := by
    have frame : m4 (259+i) = m (259+i) := by
      simp [m4, m3, m2, m1, Function.update_of_ne (show 259+i≠1 by omega),
        Function.update_of_ne (show 259+i≠4 by omega), Function.update_of_ne (show 259+i≠5 by omega),
        Function.update_of_ne (show 259+i≠6 by omega)]
    have lt : i+3 < (serialize args).length := by change i+3 < n; omega
    rw [frame, show 259+i=i+3+256 by omega, copy _ (by omega) lt, inputMemory, original]
    change (xs.map Int.ofNat ++ serializeInteger (b:ℤ)).getD i 0 = xs[i]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi : i<(xs.map Int.ofNat).length),
      List.getElem?_eq_getElem hi]
  have ofDigits : Nat.ofDigits 2 xs = a := by
    by_cases eq : a=0
    · simp [xs, binaryDigits, eq, Nat.ofDigits]
    · simp [xs, binaryDigits, eq, Nat.ofDigits_digits]
  obtain ⟨d, Rd, d1, df, dB⟩ := decode_scalar_run P 23 259 0 B m4 xs named (by decide) rfl
    (by simp [m4, m3]) (by simp [m4, m3, m2]) atCells (by simpa [ofDigits] using cap) B4
  have origD : d 1 = a := by simpa [ofDigits] using d1
  have origB : d 6 = b := by rw [df _ le_rfl]; simp [m4, m3, m2, m1]
  have dSafe := dB _ le_rfl _ Rd
  let e1 := Function.update d 0 (a:ℤ)
  have Q1 : run P ⟨28, d⟩ 1 = some ⟨29, e1⟩ := by
    change step P ⟨28, d⟩ = _
    rw [step, show P.getD 28 .halt =
      .arithmetic .add (.direct 1) (.constant 0) (.direct 0) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, e1, origD]
  let e2 := Function.update e1 1 (b:ℤ)
  have Q2 : run P ⟨28, d⟩ 2 = some ⟨30, e2⟩ := by
    apply one_step Q1
    rw [step, show P.getD 29 .halt =
      .arithmetic .add (.direct 6) (.constant 0) (.direct 1) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, e2, e1, origB]
  let e3 := Function.update e2 2 (1:ℤ)
  have Q3 : run P ⟨28, d⟩ 3 = some ⟨31, e3⟩ := by
    apply one_step Q2
    rw [step, show P.getD 30 .halt =
      .arithmetic .add (.constant 1) (.constant 0) (.direct 2) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, e3]
  let e4 := Function.update e3 3 (0:ℤ)
  have Q4 : run P ⟨28, d⟩ 4 = some ⟨32, e4⟩ := by
    apply one_step Q3
    rw [step, show P.getD 31 .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.direct 3) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, e4]
  let e5 := Function.update e4 4 (0:ℤ)
  have Q5 : run P ⟨28, d⟩ 5 = some ⟨33, e5⟩ := by
    apply one_step Q4
    rw [step, show P.getD 32 .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.direct 4) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, e5]
  let e6 := Function.update e5 5 (1:ℤ)
  have Q6 : run P ⟨28, d⟩ 6 = some ⟨34, e6⟩ := by
    apply one_step Q5
    rw [step, show P.getD 33 .halt =
      .arithmetic .add (.constant 1) (.constant 0) (.direct 5) by rfl]
    simp [ANTLocal.IntRAM.read, arithmetic, address, e6]
  have C1 : Bounded e1 B := bound_update dSafe (by simpa using cap)
  have C2 : Bounded e2 B := bound_update C1 (by simpa using order.trans cap)
  have C3 : Bounded e3 B := bound_update C2 (by change 4096*(n+1)≤B at mb; simp; omega)
  have C4 : Bounded e4 B := bound_update C3 (by simp)
  have C5 : Bounded e5 B := bound_update C4 (by simp)
  have C6 : Bounded e6 B := bound_update C5 (by change 4096*(n+1)≤B at mb; simp; omega)
  have done : Between P ⟨28, d⟩ 6 B := by
    intro e he w route
    interval_cases e
    · cases route; exact dSafe
    · rw [Q1] at route; cases route; exact C1
    · rw [Q2] at route; cases route; exact C2
    · rw [Q3] at route; cases route; exact C3
    · rw [Q4] at route; cases route; exact C4
    · rw [Q5] at route; cases route; exact C5
    · rw [Q6] at route; cases route; exact C6
  have rows : ScalarExtendedEuclid.StateRows e6 ⟨a, 1, 0⟩ ⟨b, 0, 1⟩ := by
    constructor <;> simp [e6, e5, e4, e3, e2, e1]
  have pref := run_join (run_join R R4) Rd
  have prefixSafe := bound_join (run_join R R4) (bound_join R limit through) dB
  exact ⟨e6, run_join pref Q6, rows, bound_join pref prefixSafe done⟩

/-- Canonical input and output with an actual halting run in the textbook
RAM model. This scalar path applies when the operands and their intermediate
products fit the linear cell bound, and the output fits below the scratch bank. -/
theorem canonical_bezout_executes (base a b : ℕ) (order : b ≤ a)
    (capacity : (max 1 a)*(max 1 a) ≤ 4096*((serialize [(a:ℤ), (b:ℤ)]).length+1))
    (room : (serialize [((Euclid.result a b).r:ℤ), (Euclid.result a b).s, (Euclid.result a b).t]).length ≤ base)
    (scratch : base ≤ 4096*((serialize [(a:ℤ), (b:ℤ)]).length+1)) :
    let args : List ℤ := [(a:ℤ), (b:ℤ)]
    let r := Euclid.result a b
    ∃ ticks ≤ 72*(serialize args).length+100,
      Executes (canonicalMachine base) args [(r.r:ℤ), r.s, r.t] ticks 4096 1 := by
  let args : List ℤ := [(a:ℤ), (b:ℤ)]
  let P := canonicalMachine base
  let n := (serialize args).length
  let A := 4096*(n+1)
  let r := Euclid.result a b
  let prep := (((4+(5*(n-2)+1))+5+(5*(binaryDigits b).length+1)+4) +
    (5*(binaryDigits a).length+1)) + 6
  let tailTicks := (15 * Euclid.divisions a b + 1) + outputTicks r
  have capA : a ≤ A := by
    have maxp : 0 < max 1 a := by omega
    exact (le_max_right 1 a).trans ((Nat.le_mul_of_pos_right _ maxp).trans capacity)
  obtain ⟨mem, prior, rows, prefixSafe⟩ := load_input base a b A order capA le_rfl
  change run P ⟨0, inputMemory args⟩ prep = some ⟨34, mem⟩ at prior
  obtain ⟨out, after, _, output, afterSafe⟩ :=
    certified_bezout_output base a b A mem order capacity rows (prefixSafe _ le_rfl _ prior) room scratch
  have shifted (e : ℕ) :
      run P ⟨34, mem⟩ e =
        (run (machine base) ⟨0, mem⟩ e).map (shiftState 34) :=
    shift_run readInputs (machine base) ⟨0, mem⟩ e
  have finalRun : run P ⟨34, mem⟩ tailTicks = some ⟨104, out⟩ := by
    rw [shifted, after]
    rfl
  have finalSafe : Between P ⟨34, mem⟩ tailTicks A := by
    intro e he w path
    rw [shifted] at path
    cases h : run (machine base) ⟨0, mem⟩ e with
    | none => simp [h] at path
    | some v =>
      have same : shiftState 34 v = w := by simpa [h] using path
      subst w
      exact afterSafe e he v h
  have sizes : n = (binaryDigits a).length + (binaryDigits b).length + 5 := by
    simp [n, args, serialize, serializeInteger]
    omega
  have aWidth : bitLength (a:ℤ) = (binaryDigits a).length := by
    simp [bitLength, digit_width]
  have finishCost : tailTicks+1 ≤ 51*(binaryDigits a).length+51 := by
    simpa [tailTicks, r, aWidth] using (bezout_output_time_and_width a b order).2
  have total : (prep+tailTicks)+1 ≤ 72*n+100 := by
    dsimp [prep]
    omega
  refine ⟨prep+tailTicks+1, total, prep+tailTicks, ⟨104, out⟩, rfl, run_join prior finalRun,
    rfl, output, ?_⟩
  intro e he w path i
  have safe := bound_join prior prefixSafe finalSafe e he w path i
  have grows : A ≤ 4096*((serialize args).length+e+1)^1 := by
    rw [pow_one]
    exact Nat.mul_le_mul_left _ (by dsimp [A, n]; omega)
  exact safe.trans grows

end ANT.Ch4.ScalarBezoutOutput
end

@[expose] public section

namespace ANT.Ch4.ExtendedEuclid

open ANTLocal ANTLocal.IntRAM

/-- The two coefficient columns share a sign bit. True marks the previous
t coefficient negative. The previous s coefficient then has positive sign,
and both current coefficients have the opposite signs of their columns. -/
structure PairedCoefficients where
  sPrev : ℕ
  sCurr : ℕ
  tPrev : ℕ
  tCurr : ℕ
  negative : Bool
  deriving DecidableEq

def signedMagnitude (negative : Bool) (u : ℕ) : ℤ :=
  if negative then -(u : ℤ) else u

theorem signedMagnitude_natAbs (negative : Bool) (u : ℕ) :
    (signedMagnitude negative u).natAbs = u := by
  cases negative <;> simp [signedMagnitude]

private theorem signed_subtract (negative : Bool) (u v q : ℕ) :
    signedMagnitude negative u - (q : ℤ)*signedMagnitude (!negative) v =
      signedMagnitude negative (u+q*v) := by
  cases negative <;> simp [signedMagnitude,Nat.cast_add,Nat.cast_mul] <;> ring

def PairedCoefficients.initial : PairedCoefficients := ⟨1,0,0,1,true⟩

def PairedCoefficients.afterFirst (q : ℕ) : PairedCoefficients := ⟨0,1,1,q,false⟩

def PairedCoefficients.previousRow (c : PairedCoefficients) (x : ℕ) : Euclid.Row :=
  ⟨x,signedMagnitude (!c.negative) c.sPrev,signedMagnitude c.negative c.tPrev⟩

def PairedCoefficients.currentRow (c : PairedCoefficients) (d : ℕ) : Euclid.Row :=
  ⟨d,signedMagnitude c.negative c.sCurr,signedMagnitude (!c.negative) c.tCurr⟩

def PairedCoefficients.advance (c : PairedCoefficients) (q : ℕ) : PairedCoefficients :=
  ⟨c.sCurr,c.sPrev+q*c.sCurr,c.tCurr,c.tPrev+q*c.tCurr,!c.negative⟩

/-- The first quotient is copied directly into t-current: s-current is
one, t-previous is one, and s-previous is zero. -/
theorem initial_advance (q : ℕ) :
    PairedCoefficients.initial.advance q = PairedCoefficients.afterFirst q := by
  simp [PairedCoefficients.initial,PairedCoefficients.advance,PairedCoefficients.afterFirst]

theorem advance_previousRow (c : PairedCoefficients) (q d : ℕ) :
    (c.advance q).previousRow d = c.currentRow d := by
  cases c
  simp [PairedCoefficients.advance,PairedCoefficients.previousRow,PairedCoefficients.currentRow]

theorem advance_currentRow (c : PairedCoefficients) (q x d r : ℕ) :
    let old := c.previousRow x
    let cur := c.currentRow d
    (c.advance q).currentRow r = ⟨r,old.s-(q:ℤ)*cur.s,old.t-(q:ℤ)*cur.t⟩ := by
  have a := signed_subtract (!c.negative) c.sPrev c.sCurr q
  have b := signed_subtract c.negative c.tPrev c.tCurr q
  rw [Bool.not_not] at a
  simp only [PairedCoefficients.advance,PairedCoefficients.currentRow,
    PairedCoefficients.previousRow,Bool.not_not]
  rw [a,b]

/-- This forward recursion follows the machine: emit the old row, perform
the division, and advance the two coefficient columns. Keep the final zero
row so that the full source trace can be serialized. -/
def forwardTrace (x d : ℕ) (c : PairedCoefficients) : List Euclid.Row :=
  if h : d=0 then [c.previousRow x,c.currentRow d]
  else c.previousRow x :: forwardTrace d (x%d) (c.advance (x/d))
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

def replaceBasis (c : PairedCoefficients) (z : Euclid.Row) : Euclid.Row :=
  ⟨z.r,z.s*(c.previousRow 0).s+z.t*(c.currentRow 0).s,
       z.s*(c.previousRow 0).t+z.t*(c.currentRow 0).t⟩

private def euclidRebase (q : ℕ) (z : Euclid.Row) : Euclid.Row :=
  ⟨z.r,z.t,z.s-(q:ℤ)*z.t⟩

private theorem replaceBasis_advance (c : PairedCoefficients) (q : ℕ) (z : Euclid.Row) :
    replaceBasis (c.advance q) z = replaceBasis c (euclidRebase q z) := by
  unfold replaceBasis euclidRebase
  rw [advance_previousRow,advance_currentRow c q 0 0 0]
  simp only [Euclid.Row.mk.injEq,true_and]
  constructor <;> ring

/-- The arbitrary forward registers represent the same linear combination
of the two input rows as the source trace. -/
theorem forwardTrace_basis (x d : ℕ) (c : PairedCoefficients) :
    forwardTrace x d c = (Euclid.trace x d).map (replaceBasis c) := by
  induction d using Nat.strong_induction_on generalizing x c with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      rw [forwardTrace,dif_pos rfl,Euclid.trace,dif_pos rfl]
      simp [replaceBasis,PairedCoefficients.previousRow,PairedCoefficients.currentRow]
    · have small := Nat.mod_lt x (Nat.pos_of_ne_zero zero)
      have trace : Euclid.trace x d =
          ⟨x,1,0⟩ :: (Euclid.trace d (x%d)).map (euclidRebase (x/d)) := by
        rw [Euclid.trace,dif_neg zero]
        rfl
      rw [forwardTrace,dif_neg zero,ih _ small,trace,List.map_cons,List.map_map]
      congr 1
      · simp [replaceBasis,PairedCoefficients.previousRow]
      · apply List.map_congr_left
        intro z _
        exact replaceBasis_advance c (x/d) z

theorem forwardTrace_initial (x d : ℕ) :
    forwardTrace x d PairedCoefficients.initial = Euclid.trace x d := by
  rw [forwardTrace_basis]
  have isId (z : Euclid.Row) : replaceBasis PairedCoefficients.initial z=z := by
    cases z
    simp [replaceBasis,PairedCoefficients.previousRow,PairedCoefficients.currentRow,
      PairedCoefficients.initial,signedMagnitude]
  have maps : replaceBasis PairedCoefficients.initial=id := funext isId
  rw [maps,List.map_id]

theorem forwardTrace_first (x d : ℕ) (positive : 0<d) :
    Euclid.trace x d =
      ⟨x,1,0⟩ :: forwardTrace d (x%d) (PairedCoefficients.afterFirst (x/d)) := by
  rw [←forwardTrace_initial,forwardTrace,dif_neg positive.ne',initial_advance]
  rfl

theorem forwardTrace_zero (x : ℕ) :
    Euclid.trace x 0 = [⟨x,1,0⟩,⟨0,0,1⟩] := by
  rw [Euclid.trace,dif_pos rfl]

theorem forwardTrace_equal (x : ℕ) (positive : 0<x) :
    Euclid.trace x x = [⟨x,1,0⟩,⟨x,0,1⟩,⟨0,1,-1⟩] := by
  rw [forwardTrace_first x x positive,Nat.mod_self,Nat.div_self positive,
    forwardTrace,dif_pos rfl]
  rfl

theorem forwardTrace_length (x d : ℕ) (c : PairedCoefficients) :
    2 ≤ (forwardTrace x d c).length := by
  induction d using Nat.strong_induction_on generalizing x c with
  | h d ih =>
    by_cases zero : d=0
    · subst d;rw [forwardTrace,dif_pos rfl];exact le_rfl
    · rw [forwardTrace,dif_neg zero,List.length_cons]
      have := ih _ (Nat.mod_lt x (Nat.pos_of_ne_zero zero)) d (c.advance (x/d))
      omega

/-- The last nonzero row is the previous row when the current remainder
becomes zero. This definition also gives the source row for (0,0). -/
def forwardResult (x d : ℕ) (c : PairedCoefficients) : Euclid.Row :=
  if h : d=0 then c.previousRow x
  else forwardResult d (x%d) (c.advance (x/d))
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem forwardResult_penultimate (x d : ℕ) (c : PairedCoefficients) :
    forwardResult x d c =
      (forwardTrace x d c).getD ((forwardTrace x d c).length-2) ⟨0,0,0⟩ := by
  induction d using Nat.strong_induction_on generalizing x c with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      rw [forwardResult,dif_pos rfl,forwardTrace,dif_pos rfl]
      rfl
    · have small := Nat.mod_lt x (Nat.pos_of_ne_zero zero)
      rw [forwardResult,dif_neg zero,forwardTrace,dif_neg zero,List.length_cons]
      let tail := forwardTrace d (x%d) (c.advance (x/d))
      change forwardResult d (x%d) (c.advance (x/d)) =
        (c.previousRow x :: tail).getD (tail.length+1-2) ⟨0,0,0⟩
      have atLeast := forwardTrace_length d (x%d) (c.advance (x/d))
      change 2 ≤ tail.length at atLeast
      rw [show tail.length+1-2=(tail.length-2)+1 by omega]
      exact ih _ small d (c.advance (x/d))

theorem forwardResult_initial (x d : ℕ) :
    forwardResult x d PairedCoefficients.initial = Euclid.result x d := by
  rw [forwardResult_penultimate,forwardTrace_initial]
  rfl

theorem forwardResult_first (x d : ℕ) (positive : 0<d) :
    Euclid.result x d = forwardResult d (x%d) (PairedCoefficients.afterFirst (x/d)) := by
  rw [←forwardResult_initial,forwardResult,dif_neg positive.ne',initial_advance]

def PairDeterminants (A B x d : ℕ) (c : PairedCoefficients) : Prop :=
  B=x*c.sCurr+d*c.sPrev ∧ A=x*c.tCurr+d*c.tPrev

def MagnitudesLE (M : ℕ) (c : PairedCoefficients) : Prop :=
  c.sPrev ≤ M ∧ c.sCurr ≤ M ∧ c.tPrev ≤ M ∧ c.tCurr ≤ M

theorem initial_determinants (A B : ℕ) :
    PairDeterminants A B A B PairedCoefficients.initial := by
  simp [PairDeterminants,PairedCoefficients.initial]

private theorem one_determinant_step (N x d u v : ℕ) (det : N=x*v+d*u) :
    N=d*(u+(x/d)*v)+(x%d)*v := by
  calc
    N = x*v+d*u := det
    _ = (((x%d)+d*(x/d))*v)+d*u := by rw [Nat.mod_add_div]
    _ = d*(u+(x/d)*v)+(x%d)*v := by ring

theorem determinants_advance (A B x d : ℕ) (c : PairedCoefficients)
    (det : PairDeterminants A B x d c) :
    PairDeterminants A B d (x%d) (c.advance (x/d)) := by
  exact ⟨one_determinant_step B x d c.sPrev c.sCurr det.1,
    one_determinant_step A x d c.tPrev c.tCurr det.2⟩

private theorem next_magnitude_bound (N x d u v : ℕ) (positive : 0<d) (order : d ≤ x)
    (det : N=x*v+d*u) : u ≤ N ∧ v ≤ N ∧ u+(x/d)*v ≤ N := by
  have us := Nat.le_mul_of_pos_left u positive
  have vs := Nat.le_mul_of_pos_left v (positive.trans_le order)
  have product := Nat.le_mul_of_pos_left (u+(x/d)*v) positive
  have next := one_determinant_step N x d u v det
  omega

/-- Both columns fit at the end of a positive division, including a
division that produces the terminal zero remainder. -/
theorem determinants_magnitudes (A B x d M : ℕ) (c : PairedCoefficients)
    (positive : 0<d) (order : d ≤ x) (aBound : A ≤ M) (bBound : B ≤ M)
    (det : PairDeterminants A B x d c) :
    MagnitudesLE M c ∧ MagnitudesLE M (c.advance (x/d)) := by
  obtain ⟨su,sv,sz⟩ := next_magnitude_bound B x d c.sPrev c.sCurr positive order det.1
  obtain ⟨tu,tv,tz⟩ := next_magnitude_bound A x d c.tPrev c.tCurr positive order det.2
  exact ⟨⟨su.trans bBound,sv.trans bBound,tu.trans aBound,tv.trans aBound⟩,
    ⟨sv.trans bBound,sz.trans bBound,tv.trans aBound,tz.trans aBound⟩⟩

theorem initial_magnitudes (A : ℕ) :
    MagnitudesLE (max 1 A) PairedCoefficients.initial := by
  simp [MagnitudesLE,PairedCoefficients.initial]

theorem fullWidth_fits (A : ℕ) :
    max 1 A < 2^(A.size+2) := by
  apply max_lt
  · have h : 2^2 ≤ 2^(A.size+2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact (Nat.lt_size_self A).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem advance_width_bounds (A B x d : ℕ) (c : PairedCoefficients)
    (positive : 0<d) (order : d ≤ x) (initialOrder : B ≤ A)
    (det : PairDeterminants A B x d c) :
    let W := A.size+2
    c.sPrev+(x/d)*c.sCurr < 2^W ∧ c.tPrev+(x/d)*c.tCurr < 2^W := by
  have next := (determinants_magnitudes A B x d (max 1 A) c positive order
    (le_max_right ..) (initialOrder.trans (le_max_right ..)) det).2
  exact ⟨next.2.1.trans_lt (fullWidth_fits A),next.2.2.2.trans_lt (fullWidth_fits A)⟩

end ANT.Ch4.ExtendedEuclid
end


@[expose] public section

namespace ANT.Ch4.ExtendedEuclid

open ANTLocal

theorem first_determinants (x d : ℕ) :
    PairDeterminants x d d (x%d) (PairedCoefficients.afterFirst (x/d)) := by
  rw [←initial_advance]
  exact determinants_advance x d x d _ (initial_determinants x d)

theorem first_magnitudes (x d : ℕ) (positive : 0<d) (order : d ≤ x) :
    MagnitudesLE (max 1 x) (PairedCoefficients.afterFirst (x/d)) := by
  rw [←initial_advance]
  exact (determinants_magnitudes x d x d (max 1 x) PairedCoefficients.initial positive order
    (le_max_right _ _) (order.trans (le_max_right _ _)) (initial_determinants x d)).2

theorem first_quotient_fits (x d : ℕ) (positive : 0<d) (order : d ≤ x) :
    x/d < 2^(x.size-d.size+1) := by
  let t := x.size-d.size+1
  have hd : 0<d.size := Nat.size_pos.mpr positive
  have dw := Nat.size_le_size order
  have lower : 2^(d.size-1) ≤ d := Nat.lt_size.mp (by omega)
  have exp : x.size=t+(d.size-1) := by dsimp [t];omega
  have source : x<2^x.size := Nat.lt_size_self x
  rw [exp,pow_add] at source
  have upper : x<2^t*d := source.trans_le (Nat.mul_le_mul_left _ lower)
  exact (Nat.div_lt_iff_lt_mul positive).mpr upper

private theorem previous_magnitude_le (x M : ℕ) (c : PairedCoefficients)
    (bounds : MagnitudesLE M c) :
    (c.previousRow x).s.natAbs ≤ M ∧ (c.previousRow x).t.natAbs ≤ M := by
  simpa only [PairedCoefficients.previousRow,signedMagnitude_natAbs] using
    (show c.sPrev ≤ M ∧ c.tPrev ≤ M from ⟨bounds.1,bounds.2.2.1⟩)

private theorem current_magnitude_le (d M : ℕ) (c : PairedCoefficients)
    (bounds : MagnitudesLE M c) :
    (c.currentRow d).s.natAbs ≤ M ∧ (c.currentRow d).t.natAbs ≤ M := by
  simpa only [PairedCoefficients.currentRow,signedMagnitude_natAbs] using
    (show c.sCurr ≤ M ∧ c.tCurr ≤ M from ⟨bounds.2.1,bounds.2.2.2⟩)

/-- The same bound holds for every emitted row, including the final zero row. -/
theorem forwardTrace_row_bounded (A B x d M : ℕ) (c : PairedCoefficients)
    (aBound : A ≤ M) (bBound : B ≤ M) (remainderBound : x ≤ A) (order : d ≤ x)
    (det : PairDeterminants A B x d c) (mag : MagnitudesLE M c) :
    ∀ z ∈ forwardTrace x d c, z.r ≤ A ∧ z.s.natAbs ≤ M ∧ z.t.natAbs ≤ M := by
  induction d using Nat.strong_induction_on generalizing x c with
  | h d ih =>
    intro z mem
    by_cases zero : d=0
    · subst d
      rw [forwardTrace,dif_pos rfl] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      obtain rfl|rfl := mem
      · exact ⟨remainderBound,previous_magnitude_le x M c mag⟩
      · exact ⟨Nat.zero_le _,current_magnitude_le 0 M c mag⟩
    · have positive := Nat.pos_of_ne_zero zero
      have smaller := Nat.mod_lt x positive
      rw [forwardTrace,dif_neg zero] at mem
      obtain rfl|tail := List.mem_cons.mp mem
      · exact ⟨remainderBound,previous_magnitude_le x M c mag⟩
      · have nextMag := (determinants_magnitudes A B x d M c positive order aBound bBound det).2
        exact ih _ smaller d _ (order.trans remainderBound) smaller.le
          (determinants_advance A B x d c det) nextMag _ tail

/-- All fields of the exact source trace fit in the global coefficient
word width. No positivity exclusion is needed. -/
theorem sourceRows_fit_width (A B : ℕ) (order : B ≤ A) (z : Euclid.Row)
    (mem : z ∈ Euclid.trace A B) :
    z.r<2^(A.size+2) ∧ z.s.natAbs<2^(A.size+2) ∧ z.t.natAbs<2^(A.size+2) := by
  let M := max 1 A
  rw [←forwardTrace_initial] at mem
  obtain ⟨r,s,t⟩ := forwardTrace_row_bounded A B A B M PairedCoefficients.initial
    (le_max_right _ _) (order.trans (le_max_right _ _)) le_rfl order
    (initial_determinants A B) (initial_magnitudes A) z mem
  have bound := fullWidth_fits A
  exact ⟨(r.trans (le_max_right _ _)).trans_lt bound,s.trans_lt bound,t.trans_lt bound⟩

theorem sourceTrace_tail_rows (x d : ℕ) (c : PairedCoefficients) :
    ∃ tail, forwardTrace x d c = c.previousRow x :: c.currentRow d :: tail := by
  by_cases z : d=0
  · rw [forwardTrace,dif_pos z]
    exact ⟨[],rfl⟩
  · rw [forwardTrace,dif_neg z]
    obtain ⟨tail,h⟩ : ∃ L, forwardTrace d (x%d) (c.advance (x/d)) =
        (c.advance (x/d)).previousRow d :: L := by
      by_cases final : x%d=0
      · exact ⟨_,by rw [forwardTrace,dif_pos final]⟩
      · exact ⟨_,by rw [forwardTrace,dif_neg final]⟩
    rw [h,advance_previousRow]
    exact ⟨tail,rfl⟩

end ANT.Ch4.ExtendedEuclid
end


@[expose] public section

namespace ANT.Ch4.ExtendedEuclid

open ANTLocal ANTLocal.IntRAM

private theorem trace_has_two (x d : ℕ) : 2 ≤ (Euclid.trace x d).length := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases z : d=0
    · subst d
      simp [Euclid.trace]
    · rw [Euclid.trace,dif_neg z,List.length_cons,List.length_map]
      have _ := ih _ (Nat.mod_lt x (Nat.pos_of_ne_zero z)) d
      omega

theorem divisions_after_division (x d : ℕ) (positive : 0<d) :
    Euclid.divisions x d = Euclid.divisions d (x%d)+1 := by
  have _ := trace_has_two d (x%d)
  unfold Euclid.divisions
  rw [Euclid.trace,dif_neg positive.ne',List.length_cons,List.length_map]
  omega

/-- Quotient columns of the width-adaptive binary division loop. -/
def quotientColumnCount (x d : ℕ) : ℕ :=
  if z : d=0 then 0
  else x.size-d.size+1 + quotientColumnCount d (x%d)
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero z)

theorem quotientColumnCount_exact (x d : ℕ) (order : d ≤ x) :
    quotientColumnCount x d = x.size-(x.gcd d).size + Euclid.divisions x d := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      simp [quotientColumnCount,Euclid.divisions,Euclid.trace]
    · have positive := Nat.pos_of_ne_zero zero
      have smaller := Nat.mod_lt x positive
      have next := ih _ smaller d smaller.le
      have same : d.gcd (x%d)=x.gcd d := by
        rw [Nat.gcd_comm d,←Nat.gcd_rec,Nat.gcd_comm d x]
      have oldWidth := Nat.size_le_size order
      have gcdWidth : (x.gcd d).size ≤ d.size := by
        rw [←same]
        exact Nat.size_le_size (Nat.gcd_le_left (x%d) positive)
      rw [quotientColumnCount,dif_neg zero,next,divisions_after_division x d positive,same]
      omega

private theorem size_le_width (x : ℕ) : x.size ≤ bitLength (x:ℤ) := by
  simp only [bitLength,Int.natAbs_natCast]
  exact Nat.le_max_right _ _

private theorem width_one (x : ℕ) : 1 ≤ bitLength (x:ℤ) := Nat.le_max_left _ _

theorem quotientColumnCount_le (x d : ℕ) (order : d ≤ x) :
    quotientColumnCount x d ≤ 3*bitLength (x:ℤ)+1 := by
  have len := euclid_trace_length_le x d order
  have le := Nat.size_le_size order
  have w := size_le_width x
  rw [quotientColumnCount_exact x d order]
  unfold Euclid.divisions
  omega

def firstQuotientColumns (x d : ℕ) : ℕ :=
  if d=0 then 0 else x.size-d.size+1

def remainingQuotientColumns (x d : ℕ) : ℕ :=
  if d=0 then 0 else quotientColumnCount d (x%d)

/-- Charge copying the first quotient per digit. Only the remaining
quotient digits are multiplied by the original coefficient-bank width. -/
theorem quotientColumnCount_split (x d : ℕ) :
    quotientColumnCount x d = firstQuotientColumns x d + remainingQuotientColumns x d := by
  by_cases z : d=0
  · rw [quotientColumnCount,dif_pos z]
    simp [firstQuotientColumns,remainingQuotientColumns,z]
  · rw [quotientColumnCount,dif_neg z]
    simp [firstQuotientColumns,remainingQuotientColumns,z]

theorem firstQuotientColumns_le (x d : ℕ) :
    firstQuotientColumns x d ≤ bitLength (x:ℤ) := by
  by_cases z : d=0
  · simp [firstQuotientColumns,z]
  · have pos : 0<d.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero z)
    have w := size_le_width x
    have wPos := width_one x
    unfold firstQuotientColumns
    rw [if_neg z]
    omega

theorem remainingQuotientColumns_le (x d : ℕ) :
    remainingQuotientColumns x d ≤ 3*bitLength (d:ℤ)+1 := by
  by_cases z : d=0
  · simp [remainingQuotientColumns,z]
  · simp only [remainingQuotientColumns,z,if_false]
    exact quotientColumnCount_le d (x%d) (Nat.mod_lt x (Nat.pos_of_ne_zero z)).le

def coefficientReplayClock (W bitCost rowCost exitCost x d : ℕ) : ℕ :=
  if z : d=0 then exitCost
  else bitCost*W*(x.size-d.size+1) + rowCost*W +
    coefficientReplayClock W bitCost rowCost exitCost d (x%d)
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero z)

/-- Exact accounting for the recursively visited coefficient phases. The
terminal guard is counted once, each row pass once, and each bit once. -/
theorem coefficientReplayClock_exact (W bitCost rowCost exitCost x d : ℕ) :
    coefficientReplayClock W bitCost rowCost exitCost x d =
      exitCost+bitCost*W*quotientColumnCount x d + rowCost*W*Euclid.divisions x d := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases z : d=0
    · subst d
      simp [coefficientReplayClock,quotientColumnCount,Euclid.divisions,Euclid.trace]
    · have positive := Nat.pos_of_ne_zero z
      have smaller := Nat.mod_lt x positive
      have cols : quotientColumnCount x d =
          x.size-d.size+1+quotientColumnCount d (x%d) := by rw [quotientColumnCount,dif_neg z]
      rw [coefficientReplayClock,dif_neg z,ih _ smaller,cols,divisions_after_division x d positive]
      ring

/-- The natural operation clock, with separate costs for ordinary divisions,
fixed setup, linear-width initialization, first-quotient copying, remaining
coefficient bit passes, and linear-width row emission. -/
def fullClock (ordinary fixed setup first bit row x d : ℕ) : ℕ :=
  let W := x.size+2
  ordinary+fixed+setup*W+first*firstQuotientColumns x d+
    bit*W*remainingQuotientColumns x d+row*W*(Euclid.trace x d).length

/-- Uniform source product bound for independently charged fixed instruction
costs. In particular the larger first quotient is never replayed at width W. -/
theorem fullClock_product_le (ordinary C fixed setup first bit row x d : ℕ) (order : d ≤ x)
    (core : ordinary ≤ C*bitLength (x:ℤ)*bitLength (d:ℤ)) :
    fullClock ordinary fixed setup first bit row x d ≤
      (C+fixed+3*setup+first+12*bit+15*row)*bitLength (x:ℤ)*bitLength (d:ℤ) := by
  let X := bitLength (x:ℤ)
  let D := bitLength (d:ℤ)
  let W := x.size+2
  have oneX : 1 ≤ X := width_one x
  have oneD : 1 ≤ D := width_one d
  have posD : 0<D := by omega
  have width : W ≤ 3*X := by
    dsimp [W]
    have size := size_le_width x
    omega
  have cols : remainingQuotientColumns x d ≤ 4*D := by
    have h := remainingQuotientColumns_le x d
    change remainingQuotientColumns x d ≤ 3*D+1 at h
    omega
  have rows : (Euclid.trace x d).length ≤ 5*D := by
    have h := euclid_trace_length_le x d order
    have h2 : d.size ≤ D := size_le_width d
    omega
  have fixedBound : fixed ≤ fixed*X*D := by
    have p : 1 ≤ X*D := by simpa using Nat.mul_le_mul oneX oneD
    simpa only [Nat.mul_one,Nat.mul_assoc] using Nat.mul_le_mul_left fixed p
  have setupBound : setup*W ≤ 3*setup*X*D := by
    calc
      _ ≤ setup*(3*X) := Nat.mul_le_mul_left _ width
      _ = 3*setup*X := by ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ posD
  have firstBound : first*firstQuotientColumns x d ≤ first*X*D := by
    exact (Nat.mul_le_mul_left _ (firstQuotientColumns_le x d)).trans
      (Nat.le_mul_of_pos_right _ posD)
  have bitBound : bit*W*remainingQuotientColumns x d ≤ 12*bit*X*D := by
    calc
      _ ≤ (bit*(3*X))*(4*D) := Nat.mul_le_mul (Nat.mul_le_mul_left _ width) cols
      _ = _ := by ring
  have rowBound : row*W*(Euclid.trace x d).length ≤ 15*row*X*D := by
    calc
      _ ≤ (row*(3*X))*(5*D) := Nat.mul_le_mul (Nat.mul_le_mul_left _ width) rows
      _ = _ := by ring
  change ordinary ≤ C*X*D at core
  change ordinary+fixed+setup*W+first*firstQuotientColumns x d+
    bit*W*remainingQuotientColumns x d+row*W*(Euclid.trace x d).length ≤
      (C+fixed+3*setup+first+12*bit+15*row)*X*D
  calc
    _ ≤ C*X*D+fixed*X*D+3*setup*X*D+first*X*D+12*bit*X*D+15*row*X*D :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add core fixedBound) setupBound) firstBound) bitBound) rowBound
    _ = _ := by ring

end ANT.Ch4.ExtendedEuclid
end


@[expose] public section

namespace ANT.Ch4.ExtendedEuclid

open ANTLocal ANTLocal.IntRAM

def rowEntries (r : Euclid.Row) : List ℤ := [(r.r : ℤ),r.s,r.t]

/-- The three serialized fields, excluding the one shared output header. -/
def rowCells (r : Euclid.Row) : List ℤ := (rowEntries r).flatMap serializeInteger

def traceCells (rs : List Euclid.Row) : List ℤ := rs.flatMap rowCells

theorem flat_row_count (rs : List Euclid.Row) :
    (rs.flatMap rowEntries).length=3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [rowEntries,ih,Nat.mul_succ]

theorem flattenSerializeRows (rs : List Euclid.Row) :
    (rs.flatMap rowEntries).flatMap serializeInteger = traceCells rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [traceCells,rowCells] at ih ⊢
    rw [ih]

theorem serializeRows_eq (rs : List Euclid.Row) :
    serialize (rs.flatMap rowEntries) = (((3*rs.length:ℕ):ℤ) :: traceCells rs) := by
  unfold serialize
  rw [flat_row_count,flattenSerializeRows]

theorem serializeTriples_eq (x d : ℕ) :
    serialize (Euclid.triples x d) =
      (((3*(Euclid.trace x d).length:ℕ):ℤ) :: traceCells (Euclid.trace x d)) := by
  change serialize ((Euclid.trace x d).flatMap rowEntries) = _
  exact serializeRows_eq _

theorem serializeForwardTriples_eq (x d : ℕ) :
    let rows := forwardTrace x d PairedCoefficients.initial
    serialize (Euclid.triples x d) = (((3*rows.length:ℕ):ℤ) :: traceCells rows) := by
  rw [forwardTrace_initial]
  exact serializeTriples_eq x d

theorem traceCells_cons (r : Euclid.Row) (rs : List Euclid.Row) :
    traceCells (r::rs) = rowCells r ++ traceCells rs := rfl

private theorem integer_cells_length (z : ℤ) :
    (serializeInteger z).length=bitLength z+2 := by
  unfold serializeInteger bitLength
  simp only [List.length_cons,List.length_map]
  by_cases h : z.natAbs=0
  · simp [binaryDigits,h]
  · have hsz : 1 ≤ z.natAbs.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    have len : (Nat.digits 2 z.natAbs).length=z.natAbs.size := by
      rw [Nat.digits_two_eq_bits,List.length_map,Nat.size_eq_bits_len]
    simp only [binaryDigits,h,if_false,len,max_eq_right hsz] <;> omega

private theorem fits_serializedWidth (z : ℤ) (W : ℕ) (wide : 1 ≤ W)
    (fits : z.natAbs<2^W) : (serializeInteger z).length ≤ W+2 := by
  rw [integer_cells_length]
  exact Nat.add_le_add_right (max_le wide (Nat.size_le.mpr fits)) _

/-- A fixed-width row buffer has room for each signed magnitude, including
the length and sign cells. -/
theorem rowCells_length_le (r : Euclid.Row) (W : ℕ) (wide : 1 ≤ W)
    (rr : r.r<2^W) (ss : r.s.natAbs<2^W) (tt : r.t.natAbs<2^W) :
    (rowCells r).length ≤ 3*(W+2) := by
  have rFits : (serializeInteger (r.r:ℤ)).length ≤ W+2 :=
    fits_serializedWidth _ _ wide (by simpa using rr)
  have sFits := fits_serializedWidth r.s W wide ss
  have tFits := fits_serializedWidth r.t W wide tt
  simp only [rowCells,rowEntries,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
  omega

theorem sourceRowCells_length_le (x d : ℕ) (order : d ≤ x) (r : Euclid.Row)
    (part : r ∈ Euclid.trace x d) :
    (rowCells r).length ≤ 3*((x.size+2)+2) := by
  obtain ⟨rr,ss,tt⟩ := sourceRows_fit_width x d order r part
  exact rowCells_length_le r (x.size+2) (by omega) rr ss tt

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Multiplication TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine

abbrev sPrevious := 96
abbrev sCurrent := 97
abbrev sNext := 98
abbrev coefficientSwapScratch := 99

/-- The second magnitude pair uses the same sign phase as the first;
source s and t have opposite sign conventions. -/
structure SecondCoefficientState (m : Memory) (p b a W u v : ℕ) (phase : Bool) : Prop where
  previous : m sPrevious = (p : ℤ)
  current : m sCurrent = (b : ℤ)
  next : m sNext = (a : ℤ)
  width : m coeffWidth = (W : ℤ)
  sign : m coeffSign = (if phase then 1 else 0)
  previousBits : ∀ i < W, m (p + i) = 0 ∨ m (p + i) = 1
  previousValue : wordValue m p W = (u : ℤ)
  currentBits : ∀ i < W, m (b + i) = 0 ∨ m (b + i) = 1
  currentValue : wordValue m b W = (v : ℤ)
  zeroNext : ∀ i < W, m (a + i) = 0

theorem sameWord {m n : Memory} {a w : ℕ} (frame : ∀ i < w, n (a + i) = m (a + i)) :
    wordValue n a w = wordValue m a w := by
  induction w with
  | zero => rfl
  | succ k ih =>
    rw [wordValue, wordValue, frame k (by omega), ih (fun i hi => frame i (by omega))]

theorem SecondCoefficientState.transport {m out : Memory} {p b a W u v : ℕ} {phase : Bool}
    (state : SecondCoefficientState m p b a W u v phase)
    (controls : ∀ i ∈ [sPrevious, sCurrent, sNext, coeffWidth, coeffSign], out i = m i)
    (old : ∀ i < W, out (p+i) = m (p+i))
    (current : ∀ i < W, out (b+i) = m (b+i))
    (scratch : ∀ i < W, out (a+i) = m (a+i)) :
    SecondCoefficientState out p b a W u v phase := by
  refine ⟨(controls _ (by simp)).trans state.previous,
    (controls _ (by simp)).trans state.current, (controls _ (by simp)).trans state.next,
    (controls _ (by simp)).trans state.width, (controls _ (by simp)).trans state.sign,
    ?_, (sameWord old).trans state.previousValue, ?_, (sameWord current).trans state.currentValue, ?_⟩
  · intro i hi; rw [old _ hi]; exact state.previousBits i hi
  · intro i hi; rw [current _ hi]; exact state.currentBits i hi
  · intro i hi; rw [scratch _ hi]; exact state.zeroNext i hi

def swapPointerInstructions (x y : ℕ) : Program :=
  [.arithmetic .add (.direct x) (.constant 0) (.direct coefficientSwapScratch),
   .arithmetic .add (.direct y) (.constant 0) (.direct x),
   .arithmetic .add (.direct coefficientSwapScratch) (.constant 0) (.direct y)]

def swapPointers (x y : ℕ) : Block := ⟨3, fun _ => (swapPointerInstructions x y).map Instr.deterministic⟩

theorem swapPointers_run (P : Program) (pc x y B : ℕ) (m : Memory)
    (loc : Occurs P pc (swapPointers x y))
    (distinct : x ≠ y) (hx : x ≠ coefficientSwapScratch) (hy : y ≠ coefficientSwapScratch)
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+3,out⟩ 3 B ∧
      out x = m y ∧ out y = m x ∧
      (∀ k, k ≠ x → k ≠ y → k ≠ coefficientSwapScratch → out k = m k) := by
  let u := Function.update m coefficientSwapScratch (m x)
  let v := Function.update u x (m y)
  let out := Function.update v y (m x)
  have f0 : P.getD pc .halt = .arithmetic .add (.direct x) (.constant 0) (.direct coefficientSwapScratch) :=
    loc ⟨0,by simp [swapPointers]⟩
  have f1 : P.getD (pc+1) .halt = .arithmetic .add (.direct y) (.constant 0) (.direct x) :=
    loc ⟨1,by simp [swapPointers]⟩
  have f2 : P.getD (pc+2) .halt = .arithmetic .add (.direct coefficientSwapScratch) (.constant 0) (.direct y) :=
    loc ⟨2,by simp [swapPointers]⟩
  have r0 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B := directCopyBounded f0 safe
  have r1 : BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,v⟩ 1 B := by
    simpa only [u,Function.update_of_ne hy] using directCopyBounded f1 (boundedPath_final r0)
  have r2 : BoundedPath P ⟨pc+2,v⟩ ⟨pc+3,out⟩ 1 B := by
    have scratch : v coefficientSwapScratch = m x := by
      simp only [v,u,Function.update_of_ne (Ne.symm hx),Function.update_self]
    simpa only [scratch,out] using directCopyBounded f2 (boundedPath_final r1)
  refine ⟨out,boundedPath_trans (boundedPath_trans r0 r1) r2,?_,?_,?_⟩
  · simp only [out,v,Function.update_of_ne distinct,Function.update_self]
  · simp only [out,Function.update_self]
  · intro k nx ny nt
    simp only [out,v,u,Function.update_of_ne nx,Function.update_of_ne ny,Function.update_of_ne nt]

/-- Flip a stored bit, leaving all other cells intact. -/
def coefficientFlip : Block :=
  ⟨1, fun _ => [.deterministic (.arithmetic .sub (.constant 1) (.direct coeffSign) (.direct coeffSign))]⟩

theorem coefficientFlip_run (P : Program) (pc B : ℕ) (m : Memory) (phase : Bool)
    (loc : Occurs P pc coefficientFlip) (safe : StoreBound B m) (room : 1 ≤ B)
    (sign : m coeffSign = (if phase then 1 else 0)) :
    let out := Function.update m coeffSign (if !phase then 1 else 0)
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,out⟩ 1 B ∧
      out coeffSign = (if !phase then 1 else 0) ∧ (∀ i, i ≠ coeffSign → out i = m i) := by
  have fetch : P.getD pc .halt =
      .arithmetic .sub (.constant 1) (.direct coeffSign) (.direct coeffSign) := loc ⟨0,by decide⟩
  refine ⟨?_,Function.update_self _ _ _,fun _ h => Function.update_of_ne h _ _⟩
  apply registerWrite_path fetch (x:=1) (y:=(if phase then 1 else 0))
  · rfl
  · exact congrArg some sign
  · cases phase <;> rfl
  · rfl
  · exact safe
  · cases phase <;> simp [room]

/-- Specialize an existing equality of complete tapes to a placed component. -/
theorem subblockAt (P : Program) (pc offset : ℕ) (whole part : Block)
    (loc : Occurs P pc whole) (before after : Program)
    (beforeLen : before.length = offset)
    (partLen : (deterministicCode (part.emit (pc+offset))).length = part.length)
    (fits : offset + part.length ≤ whole.length)
    (layout : deterministicCode (whole.emit pc) =
      before ++ (deterministicCode (part.emit (pc+offset)) ++ after)) :
    Occurs P (pc+offset) part := by
  intro i
  have hi := loc ⟨offset+i.val,by have := i.isLt; omega⟩
  change P.getD (pc+(offset+i.val)) .halt =
    (deterministicCode (whole.emit pc)).getD (offset+i.val) .halt at hi
  rw [layout] at hi
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show before.length ≤ offset+i.val by omega),
    beforeLen,Nat.add_sub_cancel_left,
    List.getElem?_append_left (show i.val < (deterministicCode (part.emit (pc+offset))).length from
      partLen.symm ▸ i.isLt)] at hi
  simpa only [Nat.add_assoc,List.getD_eq_getElem?_getD] using hi

end ANT.Ch4.ExtendedMachine
end

@[expose] public section
namespace ANT.Ch4.ExtendedMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Multiplication TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine

def quotientCopy (pc : ℕ) : Program :=
  [.branch .eq (.direct 0) (.direct 2) (pc + 5),
   .arithmetic .add (.indirect 0) (.constant 0) (.indirect 1),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .branch .eq (.constant 0) (.constant 0) pc]

def quotientCopyBlock : Block := ⟨5, fun pc => (quotientCopy pc).map Instr.deterministic⟩

def firstCopySetup : Block :=
  ⟨3, fun _ => ([.arithmetic .add (.direct coeffQuotient) (.constant 0) (.direct 0),
     .arithmetic .add (.direct coeffNext) (.constant 0) (.direct 1),
     .arithmetic .add (.direct coeffQuotient) (.direct coeffCount) (.direct 2)] :
     Program).map Instr.deterministic⟩

/-- The initial coefficient update copies only the recorded quotient digits. -/
def firstCoefficientRound : Block :=
  blocks [firstCopySetup, quotientCopyBlock, coefficientRotate, swapPointers sPrevious sCurrent]

structure FirstLocations (P : Program) (pc : ℕ) : Prop where
  prep : Occurs P pc firstCopySetup
  copy : Occurs P (pc + 3) quotientCopyBlock
  rotate : Occurs P (pc + 8) coefficientRotate
  exchange : Occurs P (pc + 13) (swapPointers sPrevious sCurrent)

theorem firstCoefficientRound_locations {P : Program} {pc : ℕ}
    (loc : Occurs P pc firstCoefficientRound) : FirstLocations P pc := by
  have h (a :ℕ) (b : Block) (pre post : Program) (len : pre.length = a)
      (exactLen : (deterministicCode (b.emit (pc + a))).length = b.length)
      (fits : a + b.length ≤ firstCoefficientRound.length)
      (layout : deterministicCode (firstCoefficientRound.emit pc) = pre ++ (deterministicCode (b.emit (pc + a)) ++ post)) :=
    subblockAt P pc a firstCoefficientRound b loc pre post len exactLen fits layout
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h 0 firstCopySetup []
      (quotientCopy (pc + 3) ++ (rotateInstructions ++ swapPointerInstructions sPrevious sCurrent))
      rfl rfl (by decide) rfl
  · exact h 3 quotientCopyBlock (deterministicCode (firstCopySetup.emit pc))
      (rotateInstructions ++ swapPointerInstructions sPrevious sCurrent)
      rfl rfl (by decide) rfl
  · exact h 8 coefficientRotate
      (deterministicCode (firstCopySetup.emit pc) ++ quotientCopy (pc + 3))
      (swapPointerInstructions sPrevious sCurrent)
      rfl rfl (by decide) rfl
  · exact h 13 (swapPointers sPrevious sCurrent)
      (deterministicCode (firstCopySetup.emit pc) ++ (quotientCopy (pc + 3) ++ rotateInstructions))
      [] rfl rfl (by decide) rfl

theorem firstCopySetup_run (P : Program) (pc qb a t B : ℕ) (m : Memory)
    (loc : Occurs P pc firstCopySetup) (safe : StoreBound B m)
    (qBase : m coeffQuotient = (qb : ℤ)) (count : m coeffCount = (t : ℤ))
    (target : m coeffNext = (a : ℤ)) (cap : qb + t ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 3,out⟩ 3 B ∧
      out 0 = (qb : ℤ) ∧ out 1 = (a : ℤ) ∧ out 2 = ((qb + t : ℕ) : ℤ) ∧
      ∀ i, 3 ≤ i → out i = m i := by
  let u := Function.update m 0 (qb : ℤ)
  let v := Function.update u 1 (a : ℤ)
  let out := Function.update v 2 ((qb + t : ℕ) : ℤ)
  have f0 : P.getD pc .halt = .arithmetic .add (.direct coeffQuotient) (.constant 0) (.direct 0) :=
    loc ⟨0,by decide⟩
  have f1 : P.getD (pc + 1) .halt = .arithmetic .add (.direct coeffNext) (.constant 0) (.direct 1) :=
    loc ⟨1,by decide⟩
  have f2 : P.getD (pc + 2) .halt = .arithmetic .add (.direct coeffQuotient) (.direct coeffCount) (.direct 2) :=
    loc ⟨2,by decide⟩
  have h0 : BoundedPath P ⟨pc,m⟩ ⟨pc + 1,u⟩ 1 B := by
    simpa only [qBase,u] using directCopyBounded f0 safe
  have h1 : BoundedPath P ⟨pc + 1,u⟩ ⟨pc + 2,v⟩ 1 B := by
    have a' : u coeffNext = (a : ℤ) := by simpa [u,coeffNext] using target
    simpa only [a',v] using directCopyBounded f1 (boundedPath_final h0)
  have h2 : BoundedPath P ⟨pc + 2,v⟩ ⟨pc + 3,out⟩ 1 B := by
    apply registerWrite_path f2 (x:=(qb:ℤ)) (y:=(t:ℤ))
    · change some (v coeffQuotient) = some (qb : ℤ)
      simpa [v,u,coeffQuotient] using qBase
    · change some (v coeffCount) = some (t : ℤ)
      simpa [v,u,coeffCount] using count
    · change some ((qb:ℤ) + (t:ℤ)) = some (((qb + t:ℕ):ℤ))
      rw [Int.natCast_add]
    · rfl
    · exact boundedPath_final h1
    · change (((qb + t:ℕ):ℤ)).natAbs ≤ B
      simpa only [Int.natAbs_natCast] using cap
  refine ⟨out,boundedPath_trans (boundedPath_trans h0 h1) h2,?_,?_,?_,?_⟩
  · simp [out,v,u]
  · simp [out,v]
  · exact Function.update_self _ _ _
  · intro i hi
    simp only [out,v,u,Function.update_of_ne (show i ≠ 2 by omega),
      Function.update_of_ne (show i ≠ 1 by omega),Function.update_of_ne (show i ≠ 0 by omega)]

def separatedWords (a b W : ℕ) : Prop := a + W ≤ b ∨ b + W ≤ a

theorem wordOutside {i a b W : ℕ} (h : separatedWords a b W) (hi : i < W) :
    a + i < b ∨ b + W ≤ a + i := by
  unfold separatedWords at h
  omega

def quotientDigit (q i : ℕ) : ℤ := (((q / 2 ^ i)%2 : ℕ) : ℤ)

theorem quotientDigit_eq_zero {q t i : ℕ} (fit : q < 2 ^ t) (hi : t ≤ i) :
    quotientDigit q i = 0 := by
  have enough : q < 2 ^ i := fit.trans_le (Nat.pow_le_pow_right (by decide) hi)
  simp [quotientDigit, Nat.div_eq_of_lt enough]

theorem quotientDigit_binary (q i : ℕ) : quotientDigit q i = 0 ∨ quotientDigit q i = 1 := by
  have h := Nat.mod_lt (q / 2 ^ i) (show 0 < 2 by decide)
  unfold quotientDigit
  omega

theorem quotientDigits_value {m : Memory} {q a W : ℕ}
    (fit : q < 2 ^ W) (digits : ∀ i < W, m (a + i) = quotientDigit q i) :
    wordValue m a W = (q : ℤ) := by
  have h := AdaptiveDivision.highPrefix_value m q a 0 W (by simpa [quotientDigit] using digits)
  simpa [Nat.mod_eq_of_lt fit] using h

theorem quotientCopy_executes (P : Program) (pc qb a t q B : ℕ) (m : Memory)
    (loc : Occurs P pc quotientCopyBlock) (safe : StoreBound B m)
    (hq : 3 ≤ qb) (ha : 3 ≤ a) (sep : a < qb ∨ qb + t ≤ a)
    (src : m 0=↑qb) (dst : m 1=↑a) (stop : m 2=↑(qb + t))
    (bits : ∀ i < t, m (qb + i) = quotientDigit q i) (qr : qb + t ≤ B) (ar : a + t ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 5,out⟩ (1 + 5 * t) B ∧
      (∀ i < t, out (a + i) = quotientDigit q i) ∧
      (∀ k, 2 ≤ k → (k < a ∨ a + t ≤ k) → out k = m k) := by
  have h (i : ℕ) (hi : i < 5) : P.getD (pc + i) .halt = (quotientCopy pc).getD i .halt := by
    interval_cases i <;> first | exact loc ⟨_, by decide⟩
  obtain ⟨out, path, _, moved, frame⟩ :=
    AdaptiveDivision.traceCopy_run P pc qb a t (quotientDigit q) m h hq ha sep src dst stop bits B safe qr ar
  exact ⟨out,path,moved,frame⟩

/-- The common frame ignores only the coefficient controls and written banks. -/
def retainedCoefficientCell (i : ℕ) : Prop :=
  32 ≤ i ∧ i ≠ coeffPrevious ∧ i ≠ coeffCurrent ∧ i ≠ coeffNext ∧ i ≠ coeffSign ∧
  i ≠ coeffCursor ∧ i ≠ coeffSaved ∧ i ≠ clearSaved ∧
  i ≠ sPrevious ∧ i ≠ sCurrent ∧ i ≠ sNext ∧ i ≠ coefficientSwapScratch

theorem retainedCoefficientCell_heap {i : ℕ} (h : 259 ≤ i) : retainedCoefficientCell i := by
  change 32 ≤ i ∧ i ≠ 69 ∧ i ≠ 92 ∧ i ≠ 93 ∧ i ≠ 70 ∧ i ≠ 75 ∧ i ≠ 94 ∧
    i ≠ 95 ∧ i ≠ 96 ∧ i ≠ 97 ∧ i ≠ 98 ∧ i ≠ 99
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega⟩

structure FirstGeometry (qb tp tb ta sp sb sa t W B : ℕ) : Prop where
  tPrevHigh : 259 ≤ tp
  tCurrHigh : 259 ≤ tb
  tAccHigh : 259 ≤ ta
  sPrevHigh : 259 ≤ sp
  sCurrHigh : 259 ≤ sb
  sAccHigh : 259 ≤ sa
  tPrev : separatedWords tp ta W
  tCurr : separatedWords tb ta W
  sPrev : separatedWords sp ta W
  sCurr : separatedWords sb ta W
  sAcc : separatedWords sa ta W
  digits : t ≤ W
  above : ta + W ≤ qb
  room : qb + t ≤ B

set_option maxHeartbeats 500000 in
theorem firstCoefficientRound_run (P : Program) (pc qb tp tb ta sp sb sa t W q stop B : ℕ)
    (m : Memory) (phase : Bool) (loc : Occurs P pc firstCoefficientRound)
    (g : FirstGeometry qb tp tb ta sp sb sa t W B)
    (T : CoefficientState m tp tb ta W 0 1 phase)
    (prevZero : ∀ i < W, m (tp + i) = 0)
    (S : SecondCoefficientState m sp sb sa W 1 0 phase)
    (qBase : m coeffQuotient = (qb : ℤ)) (count : m coeffCount = (t : ℤ))
    (bits : ∀ i < t, m (qb + i) = quotientDigit q i) (fit : q < 2 ^ t)
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 16,out⟩ (12 + 5 * t) B ∧
      CoefficientState out tb ta tp W 1 q (!phase) ∧
      SecondCoefficientState out sb sp sa W 0 1 (!phase) ∧
      BinaryHeap stop out ∧
      (∀ i, retainedCoefficientCell i → (i < ta ∨ ta + W ≤ i) → out i = m i) := by
  have sites := firstCoefficientRound_locations loc
  have aHigh := g.tAccHigh
  have wLean := g.digits
  have qHigh := g.above
  have cap := g.room
  obtain ⟨u, boot, lo0, lo1, lo2, uFrame⟩ :=
    firstCopySetup_run P pc qb ta t B m sites.prep safe qBase count T.next cap
  obtain ⟨v, copyPath, digits, vFrame⟩ :=
    quotientCopy_executes P (pc + 3) qb ta t q B u sites.copy (boundedPath_final boot)
      (by omega) (by omega) (by omega) lo0 lo1 lo2
      (fun i hi => (uFrame _ (by omega)).trans (bits i hi)) cap (by omega)
  have vKeep (i : ℕ) (hi : 3 ≤ i) (h : i < ta ∨ ta + t ≤ i) : v i = m i :=
    (vFrame i (by omega) h).trans (uFrame i hi)
  obtain ⟨w, rotatePath, prev, curr, next, sign, wFrame⟩ :=
    coefficientRotate_run P (pc + 8) B v phase sites.rotate (boundedPath_final copyPath)
      (by omega) ((vKeep _ (by decide) (Or.inl (by change 70 < ta; omega))).trans T.sign)
  obtain ⟨out, swapPath, sPrev, sCurr, outFrame⟩ :=
    swapPointers_run P (pc + 13) sPrevious sCurrent B w sites.exchange
      (by decide) (by decide) (by decide) (boundedPath_final rotatePath)
  have frame (i : ℕ) (hi : retainedCoefficientCell i) (h : i < ta ∨ ta + W ≤ i) : out i = m i := by
    obtain ⟨il,ip,ic,ia,isg,icr,isv,ics,isp,isc,isa,ist⟩ := hi
    exact (outFrame _ isp isc ist).trans
      ((wFrame _ ip ic ia isg isv).trans (vKeep _ (by omega) (by omega)))
  have effect (i : ℕ) (hi : 259 ≤ i) : out i = v i := by
    obtain ⟨_,ip,ic,ia,isg,_,isv,_,isp,isc,_,ist⟩ := retainedCoefficientCell_heap hi
    exact (outFrame _ isp isc ist).trans (wFrame _ ip ic ia isg isv)
  have postDigits' (i : ℕ) (hi : i < W) : out (ta + i) = quotientDigit q i := by
    by_cases small : i < t
    · exact (effect _ (by omega)).trans (digits _ small)
    · rw [effect (ta+i) (by omega),vKeep (ta+i) (by omega) (Or.inr (by omega)),T.zeroNext _ hi,
        quotientDigit_eq_zero fit (by omega)]
  have bankFrame (a : ℕ) (ha : 259 ≤ a) (sep : separatedWords a ta W) :
      ∀ i < W, out (a + i) = m (a + i) := fun i hi =>
    frame _ (retainedCoefficientCell_heap (by omega)) (wordOutside sep hi)
  have tpF := bankFrame tp g.tPrevHigh g.tPrev
  have tbF := bankFrame tb g.tCurrHigh g.tCurr
  have spF := bankFrame sp g.sPrevHigh g.sPrev
  have sbF := bankFrame sb g.sCurrHigh g.sCurr
  have saF := bankFrame sa g.sAccHigh g.sAcc
  have tState : CoefficientState out tb ta tp W 1 q (!phase) := by
    refine ⟨?_,?_,?_,?_,?_,?_,(sameWord tbF).trans T.currentValue,?_,?_,?_⟩
    · rw [outFrame coeffPrevious (by decide) (by decide) (by decide), prev,
        vKeep coeffCurrent (by decide) (Or.inl (by change 92 < ta; omega))]
      exact T.current
    · rw [outFrame coeffCurrent (by decide) (by decide) (by decide), curr,
        vKeep coeffNext (by decide) (Or.inl (by change 93 < ta; omega))]
      exact T.next
    · rw [outFrame coeffNext (by decide) (by decide) (by decide), next,
        vKeep coeffPrevious (by decide) (Or.inl (by change 69 < ta; omega))]
      exact T.previous
    · exact (frame coeffWidth (by unfold retainedCoefficientCell; decide) (Or.inl (by change 82 < ta; omega))).trans T.width
    · exact (outFrame _ (by decide) (by decide) (by decide)).trans sign
    · intro i hi; rw [tbF _ hi]; exact T.currentBits i hi
    · intro i hi; rw [postDigits' _ hi]; exact quotientDigit_binary q i
    · exact quotientDigits_value (fit.trans_le (Nat.pow_le_pow_right (by decide) wLean)) postDigits'
    · intro i hi
      exact (tpF _ hi).trans (prevZero _ hi)
  have sState : SecondCoefficientState out sb sp sa W 0 1 (!phase) := by
    refine ⟨?_,?_,?_,tState.width,tState.sign,?_,(sameWord sbF).trans S.currentValue,
      ?_,(sameWord spF).trans S.previousValue,?_⟩
    · rw [sPrev,wFrame sCurrent (by decide) (by decide) (by decide) (by decide) (by decide),
        vKeep sCurrent (by decide) (Or.inl (by change 97 < ta; omega))]
      exact S.current
    · rw [sCurr,wFrame sPrevious (by decide) (by decide) (by decide) (by decide) (by decide),
        vKeep sPrevious (by decide) (Or.inl (by change 96 < ta; omega))]
      exact S.previous
    · rw [outFrame sNext (by decide) (by decide) (by decide),
        wFrame sNext (by decide) (by decide) (by decide) (by decide) (by decide),
        vKeep sNext (by decide) (Or.inl (by change 98 < ta; omega))]
      exact S.next
    · intro i hi; rw [sbF _ hi]; exact S.currentBits i hi
    · intro i hi; rw [spF _ hi]; exact S.previousBits i hi
    · intro i hi; rw [saF _ hi]; exact S.zeroNext i hi
  have staysHeap : BinaryHeap stop out := by
    intro i hlo hstop
    by_cases target : ta ≤ i ∧ i < ta + W
    · have hk : i - ta < W := by omega
      have bit := tState.currentBits (i - ta) hk
      rw [show ta + (i - ta) = i by omega] at bit
      rcases bit with b|b <;> rw [b] <;> decide
    · rw [frame i (retainedCoefficientCell_heap hlo) (by omega)]
      exact heap i hlo hstop
  have vpath : BoundedPath P ⟨pc,m⟩ ⟨pc + 8,v⟩ (3 + (1 + 5 * t)) B :=
    boundedPath_trans boot copyPath
  have wpath : BoundedPath P ⟨pc,m⟩ ⟨pc + 13,w⟩ (3 + (1 + 5 * t) + 5) B :=
    boundedPath_trans vpath rotatePath
  have run := boundedPath_trans wpath swapPath
  rw [show 3 + (1 + 5 * t) + 5 + 3 = 12 + 5 * t by omega] at run
  exact ⟨out,run,tState,sState,staysHeap,frame⟩

end ANT.Ch4.ExtendedMachine
end

@[expose] public section
namespace ANT.Ch4.ExtendedMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Multiplication TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine

def threePointerSwap : Block :=
  blocks [swapPointers coeffPrevious sPrevious, swapPointers coeffCurrent sCurrent,
    swapPointers coeffNext sNext]

def pointerSource (i : ℕ) : ℕ :=
  if i = coeffPrevious then sPrevious else if i = sPrevious then coeffPrevious
  else if i = coeffCurrent then sCurrent else if i = sCurrent then coeffCurrent
  else if i = coeffNext then sNext else if i = sNext then coeffNext else i

theorem pointerSource_heap {i : ℕ} (h : 259 ≤ i) : pointerSource i = i := by
  unfold pointerSource
  change (if i = 69 then 96 else if i = 96 then 69
    else if i = 92 then 97 else if i = 97 then 92
    else if i = 93 then 98 else if i = 98 then 93 else i) = i
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem threePointerSwap_run (P : Program) (pc B : ℕ) (m : Memory)
    (loc : Occurs P pc threePointerSwap) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 9,out⟩ 9 B ∧
      ∀ i, i ≠ coefficientSwapScratch → out i = m (pointerSource i) := by
  let U := swapPointerInstructions coeffPrevious sPrevious
  let V := swapPointerInstructions coeffCurrent sCurrent
  let W := swapPointerInstructions coeffNext sNext
  have p0 : Occurs P pc (swapPointers coeffPrevious sPrevious) :=
    subblockAt P pc 0 _ _ loc [] (V++W) rfl rfl (by decide) rfl
  have p1 : Occurs P (pc + 3) (swapPointers coeffCurrent sCurrent) :=
    subblockAt P pc 3 _ _ loc U W rfl rfl (by decide) rfl
  have p2 : Occurs P (pc + 6) (swapPointers coeffNext sNext) :=
    subblockAt P pc 6 _ _ loc (U++V) [] rfl rfl (by decide) rfl
  obtain ⟨u, hp, uPrev, uSPrev, uFrame⟩ :=
    swapPointers_run P pc coeffPrevious sPrevious B m p0 (by decide) (by decide) (by decide) safe
  obtain ⟨v, hc, vCurr, vSCurr, vFrame⟩ :=
    swapPointers_run P (pc + 3) coeffCurrent sCurrent B u p1 (by decide) (by decide)
      (by decide) (boundedPath_final hp)
  obtain ⟨out, ha, aNext, aSNext, aFrame⟩ :=
    swapPointers_run P (pc + 6) coeffNext sNext B v p2 (by decide) (by decide)
      (by decide) (boundedPath_final hc)
  refine ⟨out,boundedPath_trans (boundedPath_trans hp hc) ha,?_⟩
  intro i hScratch
  by_cases p : i = coeffPrevious
  · subst i
    exact (aFrame _ (by decide) (by decide) (by decide)).trans
      ((vFrame _ (by decide) (by decide) (by decide)).trans uPrev)
  by_cases s : i = sPrevious
  · subst i
    exact (aFrame _ (by decide) (by decide) (by decide)).trans
      ((vFrame _ (by decide) (by decide) (by decide)).trans uSPrev)
  by_cases c : i = coeffCurrent
  · subst i
    exact (aFrame _ (by decide) (by decide) (by decide)).trans
      (vCurr.trans (uFrame _ (by decide) (by decide) (by decide)))
  by_cases d : i = sCurrent
  · subst i
    exact (aFrame _ (by decide) (by decide) (by decide)).trans
      (vSCurr.trans (uFrame _ (by decide) (by decide) (by decide)))
  by_cases a : i = coeffNext
  · subst i
    exact aNext.trans ((vFrame _ (by decide) (by decide) (by decide)).trans
      (uFrame _ (by decide) (by decide) (by decide)))
  by_cases b : i = sNext
  · subst i
    exact aSNext.trans ((vFrame _ (by decide) (by decide) (by decide)).trans
      (uFrame _ (by decide) (by decide) (by decide)))
  rw [aFrame _ a b hScratch,vFrame _ c d hScratch,uFrame _ p s hScratch,
    pointerSource,if_neg p,if_neg s,if_neg c,if_neg d,if_neg a,if_neg b]

def dualCoefficientRound : Block :=
  blocks [afterCoefficientRound, threePointerSwap, coefficientFlip,
    afterCoefficientRound, threePointerSwap]

structure DualLocations (P : Program) (pc : ℕ) : Prop where
  first : Occurs P pc afterCoefficientRound
  activate : Occurs P (pc + 66) threePointerSwap
  toggle : Occurs P (pc + 75) coefficientFlip
  second : Occurs P (pc + 76) afterCoefficientRound
  restore : Occurs P (pc + 142) threePointerSwap

theorem coefficient_seq_left {P : Program} {pc : ℕ} {a b : Block}
    (loc : Occurs P pc (seq a b))
    (len : (deterministicCode (a.emit pc)).length = a.length) : Occurs P pc a := by
  intro i
  have fetch := loc ⟨i.val,by change i.val < a.length+b.length; have := i.isLt; omega⟩
  change P.getD (pc+i.val) .halt = (deterministicCode ((seq a b).emit pc)).getD i.val .halt at fetch
  rw [show deterministicCode ((seq a b).emit pc) =
    deterministicCode (a.emit pc) ++ deterministicCode (b.emit (pc+a.length)) by
      simp [seq,deterministicCode,List.map_append]] at fetch
  have hi : i.val < (deterministicCode (a.emit pc)).length := by
    rw [len]
    exact i.isLt
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi] using fetch

theorem coefficient_seq_right {P : Program} {pc : ℕ} {a b : Block}
    (loc : Occurs P pc (seq a b))
    (len : (deterministicCode (a.emit pc)).length = a.length) :
    Occurs P (pc+a.length) b := by
  intro i
  have fetch := loc ⟨a.length+i.val,
      by change a.length+i.val < a.length+b.length; have := i.isLt; omega⟩
  change P.getD (pc+(a.length+i.val)) .halt =
    (deterministicCode ((seq a b).emit pc)).getD (a.length+i.val) .halt at fetch
  rw [show deterministicCode ((seq a b).emit pc) =
    deterministicCode (a.emit pc) ++ deterministicCode (b.emit (pc+a.length)) by
      simp [seq,deterministicCode,List.map_append]] at fetch
  simpa only [Nat.add_assoc,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show (deterministicCode (a.emit pc)).length ≤ a.length+i.val from
      len.symm ▸ Nat.le_add_right a.length i.val),len,Nat.add_sub_cancel_left] using fetch

set_option maxHeartbeats 1700000 in
theorem dualCoefficientRound_locations {P : Program} {pc : ℕ}
    (loc : Occurs P pc dualCoefficientRound) : DualLocations P pc := by
  change Occurs P pc (seq afterCoefficientRound (seq threePointerSwap (seq coefficientFlip
    (seq afterCoefficientRound (seq threePointerSwap TwoSquaresMachine.Assembly.empty))))) at loc
  have postT := coefficient_seq_right loc rfl
  have postSwap := coefficient_seq_right postT rfl
  have postFlip := coefficient_seq_right postSwap rfl
  have postS := coefficient_seq_right postFlip rfl
  exact ⟨coefficient_seq_left loc rfl,coefficient_seq_left postT rfl,
    coefficient_seq_left postSwap rfl,coefficient_seq_left postFlip rfl,
    coefficient_seq_left postS rfl⟩

end ANT.Ch4.ExtendedMachine
end

@[expose] public section
namespace ANT.Ch4.ExtendedMachine

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Multiplication TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine

theorem afterFrame_keeps {m out : Memory} {p a W i : ℕ} (frame : AfterFrame m out p a W)
    (hi : retainedCoefficientCell i) (hp : i < p ∨ p + W ≤ i) (ha : i < a ∨ a + W ≤ i) :
    out i = m i := by
  obtain ⟨ilo,ip,ib,ia,isg,ic,isv,ics,_,_,_,_⟩ := hi
  exact frame i (by omega) ip ib ia isg ic isv ics hp ha

theorem afterCoefficient_preserveHeap {m out : Memory} {p b a W u v stop : ℕ} {phase : Bool}
    (frame : AfterFrame m out p a W) (post : CoefficientState out b a p W u v phase)
    (heap : BinaryHeap stop m) : BinaryHeap stop out := by
  intro i hi ilt
  by_cases acc : a ≤ i ∧ i < a + W
  · have h := post.currentBits (i - a) (by omega)
    rw [show a + (i - a) = i by omega] at h
    rcases h with h|h <;> rw [h] <;> decide
  by_cases prev : p ≤ i ∧ i < p + W
  · have h := post.zeroNext (i - p) (by omega)
    rw [show p + (i - p) = i by omega] at h
    rw [h]
    decide
  rw [afterFrame_keeps frame (retainedCoefficientCell_heap hi) (by omega) (by omega)]
  exact heap i hi ilt

theorem afterFrame_otherWord {m out : Memory} {p a W z : ℕ} (f : AfterFrame m out p a W)
    (high : 259 ≤ z) (zp : separatedWords z p W) (za : separatedWords z a W) :
    ∀ i < W, out (z + i) = m (z + i) :=
  fun i hi => afterFrame_keeps f (retainedCoefficientCell_heap (by omega))
    (wordOutside zp hi) (wordOutside za hi)

structure DualGeometry (qb tp tb ta sp sb sa t W B : ℕ) : Prop where
  tGeometry : AfterGeometry qb tp tb ta t W B
  sGeometry : AfterGeometry qb sp sb sa t W B
  tAtQuotient : tp + W ≤ qb ∧ ta + W ≤ qb
  sAtQuotient : sp + W ≤ qb ∧ sa + W ≤ qb
  sPrevTP : separatedWords sp tp W
  sPrevTA : separatedWords sp ta W
  sCurrTP : separatedWords sb tp W
  sCurrTA : separatedWords sb ta W
  sAccTP : separatedWords sa tp W
  sAccTA : separatedWords sa ta W
  tCurrSP : separatedWords tb sp W
  tCurrSA : separatedWords tb sa W
  tAccSP : separatedWords ta sp W
  tAccSA : separatedWords ta sa W
  tPrevSP : separatedWords tp sp W
  tPrevSA : separatedWords tp sa W

set_option maxHeartbeats 1800000 in
theorem dualCoefficientRound_run (P : Program)
    (pc qb tp tb ta sp sb sa t W q ut vt us vs stop B : ℕ) (m : Memory) (phase : Bool)
    (loc : Occurs P pc dualCoefficientRound) (g : DualGeometry qb tp tb ta sp sb sa t W B)
    (T : CoefficientState m tp tb ta W ut vt phase)
    (S : SecondCoefficientState m sp sb sa W us vs phase)
    (qBase : m coeffQuotient = (qb : ℤ)) (count : m coeffCount = (t : ℤ))
    (bits : ∀ i < t, m (qb + i) = quotientDigit q i) (fit : q < 2 ^ t)
    (fitT : ut + q * vt < 2 ^ W) (fitS : us + q * vs < 2 ^ W)
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 151,out⟩ (51 + 40 * W + t * (24 + 46 * W)) B ∧
      CoefficientState out tb ta tp W vt (ut + q * vt) (!phase) ∧
      SecondCoefficientState out sb sa sp W vs (us + q * vs) (!phase) ∧
      BinaryHeap stop out ∧
      ∀ i, retainedCoefficientCell i →
        (i < tp ∨ tp + W ≤ i) → (i < ta ∨ ta + W ≤ i) →
        (i < sp ∨ sp + W ≤ i) → (i < sa ∨ sa + W ≤ i) → out i = m i := by
  have sites := dualCoefficientRound_locations loc
  have hRoom := g.tGeometry.qRoom
  have qBig := g.tGeometry.qBig
  have tpHi := g.tGeometry.prevBig
  have taHi := g.tGeometry.accBig
  have tbHi := g.tGeometry.curBig
  have spHi := g.sGeometry.prevBig
  have saHi := g.sGeometry.accBig
  have sbHi := g.sGeometry.curBig
  obtain ⟨u, tRun, tPost, tFrame⟩ := afterCoefficientRound_run P pc qb tp tb ta W t q ut vt B
    phase m sites.first g.tGeometry T qBase count bits fit fitT safe
  obtain ⟨v, swapRun, swap⟩ := threePointerSwap_run P (pc + 66) B u sites.activate (boundedPath_final tRun)
  have vSign : v coeffSign = (if !phase then 1 else 0) :=
    (swap _ (by decide)).trans tPost.sign
  obtain ⟨flipRun, flip, flipFrame⟩ := coefficientFlip_run P (pc + 75) B v (!phase)
    sites.toggle (boundedPath_final swapRun) (by omega) vSign
  let w := Function.update v coeffSign (if !(!phase) then 1 else 0)
  have wFrame (i : ℕ) (his : i ≠ coeffSign) (hit : i ≠ coefficientSwapScratch) :
      w i = u (pointerSource i) := (flipFrame i his).trans (swap i hit)
  have wHeap (i : ℕ) (hi : 259 ≤ i) : w i = u i := by
    obtain ⟨_,_,_,_,isg,_,_,_,_,_,_,it⟩ := retainedCoefficientCell_heap hi
    exact (wFrame i isg it).trans (congrArg u (pointerSource_heap hi))
  have wWord (x : ℕ) (h : 259 ≤ x) : ∀ i < W, w (x + i) = u (x + i) :=
    fun i _ => wHeap _ (by omega)
  have wp := fun i hi => (wWord sp spHi i hi).trans
    (afterFrame_otherWord tFrame spHi g.sPrevTP g.sPrevTA i hi)
  have wb := fun i hi => (wWord sb sbHi i hi).trans
    (afterFrame_otherWord tFrame sbHi g.sCurrTP g.sCurrTA i hi)
  have wa := fun i hi => (wWord sa saHi i hi).trans
    (afterFrame_otherWord tFrame saHi g.sAccTP g.sAccTA i hi)
  have wLow (i : ℕ) (ilo : 32 ≤ i) (ihi : i < 259) (ip : i ≠ coeffPrevious)
      (ic : i ≠ coeffCurrent) (inext : i ≠ coeffNext) (isg : i ≠ coeffSign)
      (icc : i ≠ coeffCursor) (isv : i ≠ coeffSaved) (ics : i ≠ clearSaved) :
      u i = m i := tFrame i ilo ip ic inext isg icc isv ics (Or.inl (by omega)) (Or.inl (by omega))
  have sActive : CoefficientState w sp sb sa W us vs phase := by
    refine ⟨?_,?_,?_,?_,?_,?_,(sameWord wp).trans S.previousValue,
      ?_,(sameWord wb).trans S.currentValue,?_⟩
    · exact (wFrame _ (by decide) (by decide)).trans
        ((wLow sPrevious (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans S.previous)
    · exact (wFrame _ (by decide) (by decide)).trans
        ((wLow sCurrent (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans S.current)
    · exact (wFrame _ (by decide) (by decide)).trans
        ((wLow sNext (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans S.next)
    · exact (wFrame _ (by decide) (by decide)).trans tPost.width
    · simpa only [w,Bool.not_not] using flip
    · intro i hi; rw [wp _ hi]; exact S.previousBits i hi
    · intro i hi; rw [wb _ hi]; exact S.currentBits i hi
    · intro i hi; rw [wa _ hi]; exact S.zeroNext i hi
  have wBase : w coeffQuotient = (qb:ℤ) :=
    (wFrame _ (by decide) (by decide)).trans
      ((wLow coeffQuotient (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans qBase)
  have wCount : w coeffCount = (t:ℤ) :=
    (wFrame _ (by decide) (by decide)).trans
      ((wLow coeffCount (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans count)
  have wBits (i : ℕ) (hi : i < t) : w (qb + i) = quotientDigit q i := by
    have pRoom := g.tAtQuotient.1
    have aRoom := g.tAtQuotient.2
    exact (wHeap _ (by omega)).trans
      ((afterFrame_keeps tFrame (retainedCoefficientCell_heap (by omega))
        (Or.inr (by omega)) (Or.inr (by omega))).trans (bits i hi))
  obtain ⟨x,sRun,sPost,sFrame⟩ := afterCoefficientRound_run P (pc + 76) qb sp sb sa W t q us vs B
    phase w sites.second g.sGeometry sActive wBase wCount wBits fit fitS (boundedPath_final flipRun)
  obtain ⟨out,unswap,unswapFrame⟩ :=
    threePointerSwap_run P (pc + 142) B x sites.restore (boundedPath_final sRun)
  have outHeap (i : ℕ) (hi : 259 ≤ i) : out i = x i := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ist⟩ := retainedCoefficientCell_heap hi
    rw [unswapFrame _ ist,pointerSource_heap hi]
  have outWord (a : ℕ) (hi : 259 ≤ a) : ∀ i < W, out (a + i) = x (a + i) :=
    fun i _ => outHeap _ (by omega)
  have tPrevF := fun i hi => (outWord tb tbHi i hi).trans
    ((afterFrame_otherWord sFrame tbHi g.tCurrSP g.tCurrSA i hi).trans (wWord tb tbHi i hi))
  have tCurrF := fun i hi => (outWord ta taHi i hi).trans
    ((afterFrame_otherWord sFrame taHi g.tAccSP g.tAccSA i hi).trans (wWord ta taHi i hi))
  have tNextF := fun i hi => (outWord tp tpHi i hi).trans
    ((afterFrame_otherWord sFrame tpHi g.tPrevSP g.tPrevSA i hi).trans (wWord tp tpHi i hi))
  have xLow (i : ℕ) (ilo : 32 ≤ i) (ihi : i < 259) (ip : i ≠ coeffPrevious)
      (ic : i ≠ coeffCurrent) (inext : i ≠ coeffNext) (isg : i ≠ coeffSign)
      (icc : i ≠ coeffCursor) (isv : i ≠ coeffSaved) (ics : i ≠ clearSaved) :
      x i = w i := sFrame i ilo ip ic inext isg icc isv ics (Or.inl (by omega)) (Or.inl (by omega))
  have doneT : CoefficientState out tb ta tp W vt (ut + q * vt) (!phase) := by
    refine ⟨?_,?_,?_,?_,?_,?_,(sameWord tPrevF).trans tPost.previousValue,
      ?_,(sameWord tCurrF).trans tPost.currentValue,?_⟩
    · exact (unswapFrame _ (by decide)).trans
        ((xLow sPrevious (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
          ((wFrame sPrevious (by decide) (by decide)).trans tPost.previous))
    · exact (unswapFrame _ (by decide)).trans
        ((xLow sCurrent (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
          ((wFrame sCurrent (by decide) (by decide)).trans tPost.current))
    · exact (unswapFrame _ (by decide)).trans
        ((xLow sNext (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
          ((wFrame sNext (by decide) (by decide)).trans tPost.next))
    · exact (unswapFrame _ (by decide)).trans sPost.width
    · exact (unswapFrame _ (by decide)).trans sPost.sign
    · intro i hi; rw [tPrevF _ hi]; exact tPost.previousBits i hi
    · intro i hi; rw [tCurrF _ hi]; exact tPost.currentBits i hi
    · intro i hi; rw [tNextF _ hi]; exact tPost.zeroNext i hi
  have doneS : SecondCoefficientState out sb sa sp W vs (us + q * vs) (!phase) := by
    refine ⟨(unswapFrame _ (by decide)).trans sPost.previous,
      (unswapFrame _ (by decide)).trans sPost.current,
      (unswapFrame _ (by decide)).trans sPost.next,doneT.width,doneT.sign,
      ?_,(sameWord (outWord sb sbHi)).trans sPost.previousValue,
      ?_,(sameWord (outWord sa saHi)).trans sPost.currentValue,?_⟩
    · intro i hi; rw [outWord sb sbHi _ hi]; exact sPost.previousBits i hi
    · intro i hi; rw [outWord sa saHi _ hi]; exact sPost.currentBits i hi
    · intro i hi; rw [outWord sp spHi _ hi]; exact sPost.zeroNext i hi
  have uHeap := afterCoefficient_preserveHeap tFrame tPost heap
  have wIsHeap : BinaryHeap stop w := fun i hi hit => by rw [wHeap i hi]; exact uHeap i hi hit
  have xHeap := afterCoefficient_preserveHeap sFrame sPost wIsHeap
  have keepHeap : BinaryHeap stop out := fun i hi hit => by rw [outHeap i hi]; exact xHeap i hi hit
  have r01 := boundedPath_trans tRun swapRun
  have r02 := boundedPath_trans r01 flipRun
  have r03 := boundedPath_trans r02 sRun
  have exec := boundedPath_trans r03 unswap
  have charge : 16+20*W+t*(12+23*W)+9+1+(16+20*W+t*(12+23*W))+9 =
       51+40*W+t*(24+46*W) := by ring
  rw [charge] at exec
  refine ⟨out,exec,doneT,doneS,keepHeap,?_⟩
  intro i retained itp ita isp isa
  have preserved := retained
  obtain ⟨_,ip,ib,ia,isg,_,_,_,ips,ibs,ias,iscratch⟩ := retained
  have ptr : pointerSource i=i := by
    rw [pointerSource,if_neg ip,if_neg ips,if_neg ib,if_neg ibs,if_neg ia,if_neg ias]
  exact ((unswapFrame _ iscratch).trans (congrArg x ptr)).trans
    ((afterFrame_keeps sFrame preserved isp isa).trans
      (((wFrame _ isg iscratch).trans (congrArg u ptr)).trans
        (afterFrame_keeps tFrame preserved itp ita)))

end ANT.Ch4.ExtendedMachine
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open ANTLocal.RandomIntRAM (deterministicCode)
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety
open InverseMachine

def baseFromWidth (register stride : ℕ) : Block :=
  blocks [ar .mul register (reg coeffWidth) (imm stride),bump register 259]

theorem baseFromWidth_run (P : Program) (pc register stride W B : ℕ) (m : Memory)
    (loc : Occurs P pc (baseFromWidth register stride)) (w : m coeffWidth=(W:ℤ))
    (room : stride*W+259 ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+2,out⟩ 2 B ∧
      out register=((stride*W+259:ℕ):ℤ) ∧ (∀ i, i ≠ register → out i=m i) := by
  let u := Function.update m register ((stride*W:ℕ):ℤ)
  let out := Function.update u register ((stride*W+259:ℕ):ℤ)
  have get0 : P.getD (pc+0) .halt =
      .arithmetic .mul (reg coeffWidth) (imm stride) (.direct register) :=
    loc ⟨0,by change 0 < 2; decide⟩
  have fetch0 : P.getD pc .halt =
      .arithmetic .mul (reg coeffWidth) (imm stride) (.direct register) := by
    simpa only [Nat.add_zero] using get0
  have fetch1 : P.getD (pc+1) .halt =
      .arithmetic .add (reg register) (imm 259) (.direct register) :=
    loc ⟨1,by change 1 < 2; decide⟩
  have lo : stride*W ≤ B := by omega
  have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B := by
    apply registerWrite_path fetch0 (x:=(W:ℤ)) (y:=(stride:ℤ)) (i:=register)
      (m:=m) (z:=((stride*W:ℕ):ℤ))
    · exact congrArg some w
    · rfl
    · simp [arithmetic,Int.natCast_mul,mul_comm]
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using lo
  have second : BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,out⟩ 1 B := by
    apply registerWrite_path fetch1 (x:=((stride*W:ℕ):ℤ)) (y:=259) (i:=register)
      (m:=u) (z:=((stride*W+259:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,u]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final first
    · simpa only [Int.natAbs_natCast] using room
  exact ⟨out,boundedPath_trans first second,by simp [out],
    fun i off => by simp only [out,u,Function.update_of_ne off]⟩

theorem boundedUnitStore {P : Program} {pc pointer index B : ℕ} {m : Memory}
    (loc : Occurs P pc (storeAt pointer (imm 1))) (ptr : m pointer=(index:ℤ))
    (safe : StoreBound B m) (one : 1 ≤ B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m index 1⟩ 1 B := by
  have fetch : P.getD (pc+0) .halt =
      .arithmetic .add (.constant 1) (.constant 0) (.indirect pointer) :=
    loc ⟨0,by change 0 < 1; decide⟩
  rw [Nat.add_zero] at fetch
  exact registerWrite_path fetch rfl rfl rfl (by rw [address,ptr]; simp) safe one

theorem positiveWord_unit {m : Memory} {p W : ℕ} (hw : 1 ≤ W)
    (digits : ∀ i < W, m (p+i)=if i=0 then 1 else 0) :
    wordValue m p W=1 := by
  have source (i : ℕ) (hi : i<W) :
      m (p+i)=(((1 / 2 ^ (0+i)) % 2:ℕ):ℤ) := by
    rw [digits _ hi]
    by_cases z : i=0
    · subst i
      decide
    · have big : 1<2^i := (Nat.lt_size_self 1).trans_le
        (Nat.pow_le_pow_right (by decide) (by
          change 1 ≤ i
          omega))
      simp [z,Nat.div_eq_of_lt big]
  have fit : 1<2^W := (Nat.lt_size_self 1).trans_le
    (Nat.pow_le_pow_right (by decide) (by change 1 ≤ W; exact hw))
  rw [highPrefix_value m 1 p 0 W source]
  simp [Nat.mod_eq_of_lt fit]

theorem positiveWord_zero {m : Memory} {p W : ℕ}
    (digits : ∀ i < W, m (p+i)=0) : wordValue m p W=0 := by
  rw [highPrefix_value m 0 p 0 W]
  · simp
  · intro i hi
    simp [digits i hi]

structure WordTriple where
  previous : ℕ
  current : ℕ
  scratch : ℕ

def WordTriple.rotate (t : WordTriple) : WordTriple := ⟨t.current,t.scratch,t.previous⟩

structure MagnitudeBanks (W low high : ℕ) (t : WordTriple) : Prop where
  prevLo : low ≤ t.previous
  curLo : low ≤ t.current
  nextLo : low ≤ t.scratch
  prevHi : t.previous+W ≤ high
  curHi : t.current+W ≤ high
  nextHi : t.scratch+W ≤ high
  prevCur : t.previous+W ≤ t.current ∨ t.current+W ≤ t.previous
  prevNext : t.previous+W ≤ t.scratch ∨ t.scratch+W ≤ t.previous
  curNext : t.current+W ≤ t.scratch ∨ t.scratch+W ≤ t.current

theorem MagnitudeBanks.rotate {W low high : ℕ} {t : WordTriple} (g : MagnitudeBanks W low high t) :
    MagnitudeBanks W low high t.rotate :=
  ⟨g.curLo,g.nextLo,g.prevLo,g.curHi,g.nextHi,g.prevHi,g.curNext,g.prevCur.symm,g.prevNext.symm⟩

def tAllocated (W : ℕ) : WordTriple := ⟨259+9*W,259+10*W,259+11*W⟩
def sAllocated (W : ℕ) : WordTriple := ⟨259+5*W,259+6*W,259+7*W⟩

theorem tAllocated_layout (W : ℕ) : MagnitudeBanks W (259+9*W) (259+12*W) (tAllocated W) := by
  unfold tAllocated
  constructor <;> dsimp <;> omega

theorem sAllocated_layout (W : ℕ) : MagnitudeBanks W (259+5*W) (259+8*W) (sAllocated W) := by
  unfold sAllocated
  constructor <;> dsimp <;> omega

/-- Exactly the Euclidean registers and the two live digit banks are carried
over between row encoders and the restoring-division block. -/
theorem liveRemainder_frame {m n : Memory} {a b u x d W : ℕ}
    (live : RoundReady m a b u x d) (window : BankWindow a b u W)
    (order : d ≤ x) (width : x.size+2 ≤ W)
    (regs : ∀ i ∈ [scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth], n i=m i)
    (words : ∀ i, 259 ≤ i → i < 259+3*W → n i=m i) :
    RoundReady n a b u x d := by
  refine ⟨(regs _ (by simp)).trans live.remPtr,(regs _ (by simp)).trans live.divPtr,
    (regs _ (by simp)).trans live.numPtr,(regs _ (by simp)).trans live.numWidth,
    (regs _ (by simp)).trans live.divWidth,?_,?_⟩
  · intro i hi
    have lo := window.uLo
    have up := window.uHi
    rw [words (u+i) (by omega) (by omega)]
    exact live.numerator i hi
  · intro i hi
    have size := Nat.size_le_size order
    have lo := window.bLo
    have up := window.bHi
    rw [words (b+i) (by omega) (by omega)]
    exact live.divisor i hi

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing

/-- Certify the exact emitted interval of an existing block inside an
already placed tape. This avoids enumerating the tape to prove each use. -/
theorem assembly_slice (P : Program) (pc off : ℕ) (whole part : Block)
    (loc : Occurs P pc whole) (takeLen : ((deterministicCode (whole.emit pc)).take off).length=off)
    (partLen : (deterministicCode (part.emit (pc+off))).length=part.length)
    (fits : off+part.length≤whole.length)
    (split : deterministicCode (whole.emit pc) =
      (deterministicCode (whole.emit pc)).take off ++
        (deterministicCode (part.emit (pc+off)) ++ (deterministicCode (whole.emit pc)).drop (off+part.length))) :
    Occurs P (pc+off) part := by
  intro i
  let input := deterministicCode (whole.emit pc)
  let partCode := deterministicCode (part.emit (pc+off))
  have h := loc ⟨off+i.val,by have := i.isLt; omega⟩
  change P.getD (pc+(off+i.val)) .halt = input.getD (off+i.val) .halt at h
  have split' : input=input.take off ++ (partCode ++ input.drop (off+part.length)) := split
  have lo : (input.take off).length≤off+i.val := by rw [takeLen]; omega
  have hi : i.val<partCode.length := by rw [partLen]; exact i.isLt
  have ltTake : (input.take off).length=off := takeLen
  rw [split'] at h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_right lo,
    ltTake,Nat.add_sub_cancel_left,List.getElem?_append_left hi,Nat.add_assoc] using h

theorem placed_slice (P : Program) (pc : ℕ) (b : Block)
    (takeLen : (P.take pc).length=pc)
    (blockLen : (deterministicCode (b.emit pc)).length=b.length)
    (layout : P=P.take pc ++ (deterministicCode (b.emit pc) ++ P.drop (pc+b.length))) :
    Occurs P pc b := by
  intro i
  have use : i.val < (deterministicCode (b.emit pc)).length := by rw [blockLen]; exact i.isLt
  have offset : (P.take pc).length ≤ pc+i.val := by rw [takeLen]; exact Nat.le_add_right _ _
  change P.getD (pc+i.val) .halt = (deterministicCode (b.emit pc)).getD i.val .halt
  conv_lhs => rw [layout]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right offset,
    takeLen,Nat.add_sub_cancel_left,List.getElem?_append_left use]

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing

/-- The length is proved once per constituent before indexing the composite. -/
theorem occurs_seq {P : Program} {pc : ℕ} {a b : Block}
    (loc : Occurs P pc (seq a b))
    (lengthA : (deterministicCode (a.emit pc)).length=a.length) :
    Occurs P pc a ∧ Occurs P (pc+a.length) b := by
  have emit : deterministicCode ((seq a b).emit pc) =
      deterministicCode (a.emit pc) ++ deterministicCode (b.emit (pc+a.length)) := by
    simp [seq,deterministicCode]
  constructor
  · intro i
    have h := loc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
    change P.getD (pc+i.val) .halt = (deterministicCode ((seq a b).emit pc)).getD i.val .halt at h
    rw [emit] at h
    have lo : i.val < (deterministicCode (a.emit pc)).length := by rw [lengthA]; exact i.isLt
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left lo] using h
  · intro i
    have h := loc ⟨a.length+i.val, Nat.add_lt_add_left i.isLt _⟩
    change P.getD (pc+(a.length+i.val)) .halt =
      (deterministicCode ((seq a b).emit pc)).getD (a.length+i.val) .halt at h
    rw [emit] at h
    have lo : (deterministicCode (a.emit pc)).length ≤ a.length+i.val := by omega
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_right lo,
      lengthA,Nat.add_sub_cancel_left,Nat.add_assoc] using h

theorem occurs_loop {P : Program} {pc : ℕ} {a b : Operand} {test : Comparison} {body : Block}
    (loc : Occurs P pc (loopUntil test a b body))
    (lengthBody : (deterministicCode (body.emit (pc+1))).length=body.length) :
    P.getD pc .halt = .branch test a b (pc+body.length+2) ∧
      Occurs P (pc+1) body ∧
      P.getD (pc+(body.length+1)) .halt = .branch .eq (imm 0) (imm 0) pc := by
  let tape := deterministicCode (body.emit (pc+1))
  let back : Instruction := .branch .eq (imm 0) (imm 0) pc
  have emit : deterministicCode ((loopUntil test a b body).emit pc) =
      .branch test a b (pc+body.length+2) :: (tape ++ [back]) := by
    simp [loopUntil,deterministicCode,tape,back,jump]
  have tapeLen : tape.length=body.length := lengthBody
  refine ⟨?_,?_,?_⟩
  · have h := loc ⟨0,by change 0 < body.length+2; omega⟩
    rw [emit] at h
    simpa only [Nat.add_zero,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some] using h
  · intro i
    have h := loc ⟨i.val+1,by change i.val+1 < body.length+2; have := i.isLt; omega⟩
    change P.getD (pc+(i.val+1)) .halt =
        (deterministicCode ((loopUntil test a b body).emit pc)).getD (i.val+1) .halt at h
    rw [emit] at h
    have lo : i.val < tape.length := by rw [tapeLen]; exact i.isLt
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
      List.getElem?_append_left lo,Nat.add_assoc,Nat.add_comm 1 i.val] using h
  · have h := loc ⟨body.length+1,by change body.length+1 < body.length+2; omega⟩
    change P.getD (pc+(body.length+1)) .halt =
        (deterministicCode ((loopUntil test a b body).emit pc)).getD (body.length+1) .halt at h
    rw [emit] at h
    have lo : tape.length ≤ body.length := tapeLen.le
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
      List.getElem?_append_right lo,tapeLen,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] using h

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open ANTLocal.RandomIntRAM (deterministicCode)
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety
open InverseMachine ExtendedMachine

def expandedBootBlock : Block :=
  blocks [baseFromWidth sPrevious 5,baseFromWidth sCurrent 6,baseFromWidth sNext 7,
    storeAt sPrevious (imm 1),storeAt coeffCurrent (imm 1)]

structure ExpandedBootLocations (P : Program) (pc : ℕ) : Prop where
  previous : Occurs P pc (baseFromWidth sPrevious 5)
  current : Occurs P (pc+2) (baseFromWidth sCurrent 6)
  scratch : Occurs P (pc+4) (baseFromWidth sNext 7)
  sUnit : Occurs P (pc+6) (storeAt sPrevious (imm 1))
  tUnit : Occurs P (pc+7) (storeAt coeffCurrent (imm 1))

theorem expandedBoot_placement {P : Program} {pc : ℕ} (loc : Occurs P pc expandedBootBlock) :
    ExpandedBootLocations P pc := by
  refine ⟨?_,assembly_slice P pc 2 expandedBootBlock (baseFromWidth sCurrent 6) loc rfl rfl (by decide) rfl,
    assembly_slice P pc 4 expandedBootBlock (baseFromWidth sNext 7) loc rfl rfl (by decide) rfl,
    assembly_slice P pc 6 expandedBootBlock (storeAt sPrevious (imm 1)) loc rfl rfl (by decide) rfl,
    assembly_slice P pc 7 expandedBootBlock (storeAt coeffCurrent (imm 1)) loc rfl rfl (by decide) rfl⟩
  simpa only [Nat.add_zero] using
    (assembly_slice P pc 0 expandedBootBlock (baseFromWidth sPrevious 5) loc rfl rfl (by decide) rfl)

structure CoreState (m : Memory) (x d W B : ℕ) (r t s : WordTriple)
    (c : PairedCoefficients) : Prop where
  ready : RoundReady m r.scratch r.current r.previous x d
  banks : TripleBanks r.scratch r.current r.previous W
  window : BankWindow r.scratch r.current r.previous W
  tState : CoefficientState m t.previous t.current t.scratch W c.tPrev c.tCurr c.negative
  sState : SecondCoefficientState m s.previous s.current s.scratch W c.sPrev c.sCurr c.negative
  tBanks : MagnitudeBanks W (259+9*W) (259+12*W) t
  sBanks : MagnitudeBanks W (259+5*W) (259+8*W) s
  quotient : m quotientBaseReg = ((259+12*W:ℕ):ℤ)
  binary : BinaryHeap (259+15*W) m
  safe : StoreBound B m

theorem CoreState.transported {m out : Memory} {x d W B : ℕ} {r t s : WordTriple}
    {c : PairedCoefficients} (initial : CoreState m x d W B r t s c)
    (order : d ≤ x) (width : x.size+2 ≤ W)
    (low : ∀ i ∈ [scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth,
      coeffPrevious,coeffCurrent,coeffNext,coeffWidth,coeffSign,sPrevious,sCurrent,sNext,
      quotientBaseReg], out i=m i)
    (high : ∀ i, 259 ≤ i → i < 259+15*W → out i=m i)
    (safe : StoreBound B out) :
    CoreState out x d W B r t s c := by
  have transfer (k : ℕ) (hk : k < 259+15*W) (kl : 259 ≤ k) : out k=m k := high k kl hk
  have s0 := initial.sBanks.prevLo
  have s1 := initial.sBanks.curLo
  have s2 := initial.sBanks.nextLo
  have s3 := initial.sBanks.prevHi
  have s4 := initial.sBanks.curHi
  have s5 := initial.sBanks.nextHi
  have t0 := initial.tBanks.prevLo
  have t1 := initial.tBanks.curLo
  have t2 := initial.tBanks.nextLo
  have t3 := initial.tBanks.prevHi
  have t4 := initial.tBanks.curHi
  have t5 := initial.tBanks.nextHi
  refine ⟨liveRemainder_frame initial.ready initial.window order width ?_ (fun i h₁ h₂ => high i h₁ (by omega)),
    initial.banks,initial.window,initial.tState.transport ?_ ?_ ?_ ?_,
    initial.sState.transport ?_ ?_ ?_ ?_,initial.tBanks,initial.sBanks,
    (low _ (by simp)).trans initial.quotient,?_,safe⟩
  · intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact low _ (by simp)
  · intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact low _ (by simp)
  · exact fun i hi => transfer _ (by omega) (by omega)
  · exact fun i hi => transfer _ (by omega) (by omega)
  · exact fun i hi => transfer _ (by omega) (by omega)
  · intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact low _ (by simp)
  · exact fun i hi => transfer _ (by omega) (by omega)
  · exact fun i hi => transfer _ (by omega) (by omega)
  · exact fun i hi => transfer _ (by omega) (by omega)
  · intro i lo hi
    rw [high i lo hi]
    exact initial.binary i lo hi

theorem expandedBoot_run (P : Program) (pc W B : ℕ) (m : Memory)
    (loc : Occurs P pc expandedBootBlock) (width : m coeffWidth=(W:ℤ))
    (tPointer : m coeffCurrent=((259+10*W:ℕ):ℤ))
    (wPos : 0 < W) (room : 259+15*W ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+8,out⟩ 8 B ∧
      out sPrevious=((259+5*W:ℕ):ℤ) ∧ out sCurrent=((259+6*W:ℕ):ℤ) ∧
      out sNext=((259+7*W:ℕ):ℤ) ∧ out (259+5*W)=1 ∧ out (259+10*W)=1 ∧
      (∀ i, i ≠ sPrevious → i ≠ sCurrent → i ≠ sNext → i ≠ 259+5*W → i ≠ 259+10*W → out i=m i) := by
  have ins := expandedBoot_placement loc
  obtain ⟨u,one,r96,uf⟩ := baseFromWidth_run P pc sPrevious 5 W B m ins.previous width (by omega) safe
  have w1 := (uf coeffWidth (by decide)).trans width
  obtain ⟨v,two,r97,vf⟩ := baseFromWidth_run P (pc+2) sCurrent 6 W B u ins.current w1
    (by omega) (boundedPath_final one)
  have w2 := (vf coeffWidth (by decide)).trans w1
  obtain ⟨p,three,r98,pf⟩ := baseFromWidth_run P (pc+4) sNext 7 W B v ins.scratch w2
    (by omega) (boundedPath_final two)
  have stable (i : ℕ) (i96 : i ≠ sPrevious) (i97 : i ≠ sCurrent) (i98 : i ≠ sNext) : p i=m i :=
    (pf i i98).trans ((vf i i97).trans (uf i i96))
  have firstPtr : p sPrevious=((259+5*W:ℕ):ℤ) := by
    rw [pf _ (by decide),vf _ (by decide),r96,Nat.add_comm]
  have tPtr : p coeffCurrent=((259+10*W:ℕ):ℤ) :=
    (stable _ (by decide) (by decide) (by decide)).trans tPointer
  let q := Function.update p (259+5*W) 1
  let out := Function.update q (259+10*W) 1
  have sUnit := boundedUnitStore ins.sUnit firstPtr (by simpa only [Nat.add_assoc] using boundedPath_final three)
    (by omega : 1 ≤ B)
  have tUnit := boundedUnitStore ins.tUnit (show q coeffCurrent=((259+10*W:ℕ):ℤ) from
    (Function.update_of_ne (by change 92 ≠ 259+5*W; omega) _ _).trans tPtr)
    (by simpa only [q,Nat.add_assoc] using boundedPath_final sUnit) (by omega : 1 ≤ B)
  have unaffected (i : ℕ) (off₁ : i ≠ 259+5*W) (off₂ : i ≠ 259+10*W) : out i=p i := by
    simp only [out,q,Function.update_of_ne off₁,Function.update_of_ne off₂]
  refine ⟨out,?_,?_,?_,?_,?_,by simp [out],fun i r0 r1 r2 r3 r4 =>
    (unaffected i r3 r4).trans (stable i r0 r1 r2)⟩
  · exact boundedPath_trans one (boundedPath_trans two (boundedPath_trans
      (by simpa only [Nat.add_assoc] using three) (boundedPath_trans sUnit tUnit)))
  · rw [unaffected _ (by change 96 ≠ 259+5*W; omega) (by change 96 ≠ 259+10*W; omega)]
    exact firstPtr
  · rw [unaffected _ (by change 97 ≠ 259+5*W; omega) (by change 97 ≠ 259+10*W; omega),pf _ (by decide),
      r97,Nat.add_comm]
  · rw [unaffected _ (by change 98 ≠ 259+5*W; omega) (by change 98 ≠ 259+10*W; omega),r98,Nat.add_comm]
  · simp only [out,q,Function.update_of_ne (by omega : 259+5*W ≠ 259+10*W),Function.update_self]

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid

open InverseMachine ExtendedMachine

theorem magnitudeBank_afterGeometry {W low high t B : ℕ} {b : WordTriple}
    (geom : MagnitudeBanks W low high b) (lowBound : 259 ≤ low)
    (highBound : high ≤ 259+12*W) (room : 259+12*W+t ≤ B) :
    AfterGeometry (259+12*W) b.previous b.current b.scratch t W B := by
  obtain ⟨pLo,cLo,aLo,pHi,cHi,aHi,pc,pa,ca⟩ := geom
  refine ⟨⟨by omega,by omega,by omega,room,by omega,by omega,Or.inr (by omega),ca⟩,
    by omega,by omega,pa,pc⟩

theorem magnitudeBanks_firstGeometry {W t B : ℕ} {T S : WordTriple}
    (TG : MagnitudeBanks W (259+9*W) (259+12*W) T)
    (SG : MagnitudeBanks W (259+5*W) (259+8*W) S)
    (fit : t ≤ W) (room : 259+12*W+t ≤ B) :
    FirstGeometry (259+12*W) T.previous T.current T.scratch
      S.previous S.current S.scratch t W B := by
  obtain ⟨tpLo,tcLo,taLo,tpHi,tcHi,taHi,tpc,tpa,tca⟩ := TG
  obtain ⟨spLo,scLo,saLo,spHi,scHi,saHi,spc,spa,sca⟩ := SG
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    tpa,tca,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),fit,taHi,room⟩

theorem magnitudeBanks_dualGeometry {W t B : ℕ} {T S : WordTriple}
    (TG : MagnitudeBanks W (259+9*W) (259+12*W) T)
    (SG : MagnitudeBanks W (259+5*W) (259+8*W) S)
    (room : 259+12*W+t ≤ B) :
    DualGeometry (259+12*W) T.previous T.current T.scratch
      S.previous S.current S.scratch t W B := by
  have tAfter := magnitudeBank_afterGeometry (t:=t) TG (by omega) (by omega) room
  have sAfter := magnitudeBank_afterGeometry (t:=t) SG (by omega) (by omega) room
  obtain ⟨tpLo,tcLo,taLo,tpHi,tcHi,taHi,tpc,tpa,tca⟩ := TG
  obtain ⟨spLo,scLo,saLo,spHi,scHi,saHi,spc,spa,sca⟩ := SG
  exact ⟨tAfter,sAfter,⟨tpHi,taHi⟩,⟨by omega,by omega⟩,
    Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),
    Or.inl (by omega),Or.inl (by omega),Or.inr (by omega),Or.inr (by omega),
    Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.SignedTrace

open ANTLocal ANTLocal.IntRAM AdaptiveDivision
open ANTLocal.RandomIntRAM (deterministicCode Instr)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open InverseReadout InverseMachine

abbrev savedCursor := 106
abbrev savedRemainder := 107
abbrev savedScanWidth := 108

def signedPrepInstructions (source : ℕ) : Program :=
  [.arithmetic .add (.direct traceCursor) (.constant 0) (.direct savedCursor),
   .arithmetic .add (.direct scanRemainder) (.constant 0) (.direct savedRemainder),
   .arithmetic .add (.direct scanWidth) (.constant 0) (.direct savedScanWidth),
   .arithmetic .add (.direct source) (.constant 0) (.direct scanRemainder),
   .arithmetic .add (.direct coeffWidth) (.constant 0) (.direct scanWidth)]

def signedPrepBlock (source : ℕ) : Block :=
  ⟨5, fun _ => (signedPrepInstructions source).map Instr.deterministic⟩

/-- Set the sign on a nonzero magnitude, then restore the live Euclidean controls. -/
def signedPatchInstructions (pc : ℕ) (flip : Bool) : Program :=
  [.branch .eq (.direct trimmedWidth) (.constant 0) (pc+3),
   .branch .ne (.direct coeffSign) (.constant (if flip then 0 else 1)) (pc+3),
   .arithmetic .add (.constant 1) (.constant 0) (.indirect savedCursor),
   .arithmetic .add (.direct savedRemainder) (.constant 0) (.direct scanRemainder),
   .arithmetic .add (.direct savedScanWidth) (.constant 0) (.direct scanWidth)]

def signedPatchBlock (flip : Bool) : Block :=
  ⟨5, fun pc => (signedPatchInstructions pc flip).map Instr.deterministic⟩

private theorem copyRegister {P : Program} {pc src dst B : ℕ} {m : Memory} {v : ℤ}
    (found : P.getD pc .halt = .arithmetic .add (.direct src) (.constant 0) (.direct dst))
    (h : m src = v) (bm : BoundedMemory m B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m dst v⟩ 1 B := by
  have stepOnce : Path P ⟨pc,m⟩ ⟨pc+1,Function.update m dst v⟩ 1 := by
    apply path1
    rw [step,found]
    simp [ANTLocal.IntRAM.read,address,arithmetic,h]
  exact BoundedPath.single stepOnce bm (bm.write (by rw [←h]; exact bm _))

theorem signedPrep_run (P : Program) (pc src a w c B : ℕ) (m : Memory)
    (loc : Occurs P pc (signedPrepBlock src)) (low : 64 ≤ src) (upper : src < 106)
    (cursor : m traceCursor=(c:ℤ)) (source : m src=(a:ℤ)) (width : m coeffWidth=(w:ℤ))
    (safe : BoundedMemory m B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+5,out⟩ 5 B ∧
      out scanRemainder=(a:ℤ) ∧ out scanWidth=(w:ℤ) ∧
      out savedCursor=(c:ℤ) ∧ out savedRemainder=m scanRemainder ∧ out savedScanWidth=m scanWidth ∧
      (∀ k, k ≠ scanRemainder → k ≠ scanWidth → k ≠ savedCursor →
        k ≠ savedRemainder → k ≠ savedScanWidth → out k=m k) := by
  let s := Function.update m savedCursor (c:ℤ)
  let t := Function.update s savedRemainder (m scanRemainder)
  let u := Function.update t savedScanWidth (m scanWidth)
  let v := Function.update u scanRemainder (a:ℤ)
  let out := Function.update v scanWidth (w:ℤ)
  have r0 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B :=
    copyRegister (loc ⟨0,by change 0 < 5; decide⟩) cursor safe
  have r1 : BoundedPath P ⟨pc+1,s⟩ ⟨pc+2,t⟩ 1 B := by
    exact copyRegister (loc ⟨1,by change 1 < 5; decide⟩) (by simp [s,savedCursor,scanRemainder]) r0.output
  have r2 : BoundedPath P ⟨pc+2,t⟩ ⟨pc+3,u⟩ 1 B := by
    exact copyRegister (loc ⟨2,by change 2 < 5; decide⟩) (by simp [t,s,savedRemainder,savedCursor,scanWidth]) r1.output
  have r3 : BoundedPath P ⟨pc+3,u⟩ ⟨pc+4,v⟩ 1 B := by
    exact copyRegister (loc ⟨3,by change 3 < 5; decide⟩)
      (by simpa only [u,t,s,Function.update_of_ne (show src ≠ savedCursor by change src ≠ 106;omega),
        Function.update_of_ne (show src ≠ savedRemainder by change src ≠ 107;omega),
        Function.update_of_ne (show src ≠ savedScanWidth by change src ≠ 108;omega)] using source) r2.output
  have r4 : BoundedPath P ⟨pc+4,v⟩ ⟨pc+5,out⟩ 1 B := by
    exact copyRegister (loc ⟨4,by change 4 < 5; decide⟩)
      (by simp [v,u,t,s,coeffWidth,scanRemainder,savedScanWidth,savedRemainder,savedCursor,width]) r3.output
  refine ⟨out,(((r0.trans r1).trans r2).trans r3).trans r4,?_,?_,?_,?_,?_,?_⟩
  · simp [out,v,scanWidth,scanRemainder]
  · simp [out]
  · simp [out,v,u,t,s,scanWidth,scanRemainder,savedScanWidth,savedRemainder,savedCursor]
  · simp [out,v,u,t,scanWidth,scanRemainder,savedScanWidth,savedRemainder]
  · simp [out,v,u,scanWidth,scanRemainder,savedScanWidth]
  · intro k k32 k35 k106 k107 k108
    simp only [out,v,u,t,s,Function.update_of_ne k32,Function.update_of_ne k35,
      Function.update_of_ne k106,Function.update_of_ne k107,Function.update_of_ne k108]

/-- The staged sign of the represented integer. Zero uses the canonical sign 0. -/
def signedBit (flip negative : Bool) (x : ℕ) : ℤ :=
  if x=0 then 0 else if (if flip then !negative else negative) then 1 else 0

set_option maxHeartbeats 1200000 in
theorem signedPatch_run (P : Program) (pc c x B : ℕ) (m : Memory) (flip negative : Bool)
    (loc : Occurs P pc (signedPatchBlock flip)) (above : 109 ≤ c)
    (atC : m savedCursor=(c:ℤ)) (width : m trimmedWidth=(x.size:ℤ))
    (sign : m coeffSign=(if negative then 1 else 0))
    (baseSign : m c=0) (safe : BoundedMemory m B) (one : 1 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+5,out⟩ 5 B ∧
      out c=signedBit flip negative x ∧
      out scanRemainder=m savedRemainder ∧ out scanWidth=m savedScanWidth ∧
      ∀ k, k ≠ c → k ≠ scanRemainder → k ≠ scanWidth → out k=m k := by
  have f0 : P.getD pc .halt=.branch .eq (.direct trimmedWidth) (.constant 0) (pc+3) :=
    loc ⟨0,by change 0 < 5; decide⟩
  have f1 : P.getD (pc+1) .halt=
      .branch .ne (.direct coeffSign) (.constant (if flip then 0 else 1)) (pc+3) :=
    loc ⟨1,by change 1 < 5; decide⟩
  have f2 : P.getD (pc+2) .halt=.arithmetic .add (.constant 1) (.constant 0) (.indirect savedCursor) :=
    loc ⟨2,by change 2 < 5; decide⟩
  have f3 : P.getD (pc+3) .halt=.arithmetic .add (.direct savedRemainder) (.constant 0) (.direct scanRemainder) :=
    loc ⟨3,by change 3 < 5; decide⟩
  have f4 : P.getD (pc+4) .halt=.arithmetic .add (.direct savedScanWidth) (.constant 0) (.direct scanWidth) :=
    loc ⟨4,by change 4 < 5; decide⟩
  have skipZeros : Path P ⟨pc,m⟩ ⟨if x=0 then pc+3 else pc+1,m⟩ 1 := by
    apply path1
    rw [step,f0]
    have zero : x.size=0 ↔ x=0 := by
      constructor
      · intro h
        by_contra nz
        exact (Nat.size_pos.mpr (Nat.pos_of_ne_zero nz)).ne' h
      · intro h; subst x; rfl
    simp [ANTLocal.IntRAM.read,comparison,width,zero]
  let needs := if flip then !negative else negative
  have signPick : Path P ⟨pc+1,m⟩ ⟨if needs then pc+2 else pc+3,m⟩ 1 := by
    apply path1
    rw [step,f1]
    cases flip <;> cases negative <;> simp [ANTLocal.IntRAM.read,comparison,sign,needs]
  let z1 := Function.update m c 1
  have stored : Path P ⟨pc+2,m⟩ ⟨pc+3,z1⟩ 1 := by
    apply path1
    rw [step,f2]
    simp [ANTLocal.IntRAM.read,address,arithmetic,atC,z1]
  have z1Safe : BoundedMemory z1 B := safe.write (by simpa using one)
  have patch : ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+3,z⟩ 3 B ∧
      z c=signedBit flip negative x ∧ ∀ k, k ≠ c → z k=m k := by
    by_cases zero : x=0
    · rw [if_pos zero] at skipZeros
      exact ⟨m,(BoundedPath.single skipZeros safe safe).widen (by decide),
        by simpa only [signedBit,zero,if_true] using baseSign,fun _ _ => rfl⟩
    · rw [if_neg zero] at skipZeros
      by_cases desired : needs
      · rw [if_pos desired] at signPick
        have joined := ((BoundedPath.single skipZeros safe safe).trans
          (BoundedPath.single signPick safe safe)).trans (BoundedPath.single stored safe z1Safe)
        refine ⟨z1,joined,?_,fun k notC => Function.update_of_ne notC _ _⟩
        simp [z1,signedBit,zero,show (if flip then !negative else negative)=true from desired]
      · rw [if_neg desired] at signPick
        have joined := (BoundedPath.single skipZeros safe safe).trans (BoundedPath.single signPick safe safe)
        refine ⟨m,joined.widen (by decide),?_,fun _ _ => rfl⟩
        have noWant : ¬ ((if flip then !negative else negative) = true) := desired
        simpa only [signedBit,if_neg zero,if_neg noWant] using baseSign
  obtain ⟨z,path,signAt,unchanged⟩ := patch
  let restoreR := Function.update z scanRemainder (m savedRemainder)
  let out := Function.update restoreR scanWidth (m savedScanWidth)
  have first : BoundedPath P ⟨pc+3,z⟩ ⟨pc+4,restoreR⟩ 1 B :=
    copyRegister f3 (unchanged _ (by change 107 ≠ c;omega)) path.output
  have last : BoundedPath P ⟨pc+4,restoreR⟩ ⟨pc+5,out⟩ 1 B :=
    copyRegister f4
      ((Function.update_of_ne (by decide : savedScanWidth ≠ scanRemainder) _ _).trans
        (unchanged _ (by change 108 ≠ c;omega))) first.output
  refine ⟨out,(path.trans first).trans last,?_,?_,?_,?_⟩
  · simpa only [out,restoreR,Function.update_of_ne (show c ≠ scanWidth by change c ≠ 35;omega),
      Function.update_of_ne (show c ≠ scanRemainder by change c ≠ 32;omega)] using signAt
  · simp [out,restoreR,scanRemainder,scanWidth]
  · simp [out]
  · intro k hc hr hw
    simpa only [out,restoreR,Function.update_of_ne hr,Function.update_of_ne hw] using unchanged k hc

end ANT.Ch4.SignedTrace


namespace ANT.Ch4.SignedTrace

open ANTLocal ANTLocal.IntRAM AdaptiveDivision
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open InverseReadout InverseMachine

def signedAppendBlock (source : ℕ) (flip : Bool) : Block :=
  ⟨34, fun pc => (signedPrepBlock source).emit pc ++ trimBlock.emit (pc+5) ++
    (traceAppendBlock scanRemainder trimmedWidth).emit (pc+12) ++ (signedPatchBlock flip).emit (pc+29)⟩

def signedScratch (k : ℕ) : Prop :=
  k=ptr ∨ k=trimmedWidth ∨ k=savedCursor ∨ k=savedRemainder ∨ k=savedScanWidth

def SignedAppendFrame (before after : Memory) (c count : ℕ) : Prop :=
  ∀ k, 3 ≤ k → k ≠ traceCursor → k ≠ traceCount → ¬signedScratch k →
    (k<c ∨ c+count ≤ k) → after k=before k

theorem signedSlice {P : Program} {pc off : ℕ} {outer inside : Block}
    (here : Occurs P pc outer) (pre post : Program) (width : pre.length=off)
    (layout : deterministicCode (outer.emit pc) =
      pre ++ deterministicCode (inside.emit (pc+off)) ++ post)
    (actual : (deterministicCode (inside.emit (pc+off))).length=inside.length)
    (range : off+inside.length ≤ outer.length) : Occurs P (pc+off) inside := by
  intro i
  have idx : off+i.val<outer.length := by have z := i.isLt; omega
  have h := here ⟨off+i.val,idx⟩
  change P.getD (pc+(off+i.val)) .halt=(deterministicCode (outer.emit pc)).getD (off+i.val) .halt at h
  conv_rhs at h =>
    rw [layout,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      width,Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [actual]; exact i.isLt),
      ← List.getD_eq_getElem?_getD]
  simpa only [Nat.add_assoc] using h

private theorem signedAppend_placement {P : Program} {pc source : ℕ} {flip : Bool}
    (loc : Occurs P pc (signedAppendBlock source flip)) :
    Occurs P pc (signedPrepBlock source) ∧ Occurs P (pc+5) trimBlock ∧
      Occurs P (pc+12) (traceAppendBlock scanRemainder trimmedWidth) ∧
      Occurs P (pc+29) (signedPatchBlock flip) := by
  let a := deterministicCode ((signedPrepBlock source).emit pc)
  let b := deterministicCode (trimBlock.emit (pc+5))
  let c := deterministicCode ((traceAppendBlock scanRemainder trimmedWidth).emit (pc+12))
  let d := deterministicCode ((signedPatchBlock flip).emit (pc+29))
  have tape : deterministicCode ((signedAppendBlock source flip).emit pc)=a++b++c++d := by
    simp only [signedAppendBlock,deterministicCode,List.map_append]
    rfl
  have ar : a.length=5 := rfl
  have br : b.length=7 := rfl
  have cr : c.length=17 := rfl
  have dr : d.length=5 := rfl
  refine ⟨?_,?_,?_,?_⟩
  · exact signedSlice (off:=0) (inside:=signedPrepBlock source) loc [] (b++c++d) rfl
      (by rw [tape]; simp only [a,Nat.add_zero,List.nil_append,List.append_assoc]) ar (by change 5 ≤ 34; decide)
  · exact signedSlice (off:=5) (inside:=trimBlock) loc a (c++d) ar
      (by rw [tape]; simp only [b,List.append_assoc]) br (by change 12 ≤ 34; decide)
  · exact signedSlice (off:=12) (inside:=traceAppendBlock scanRemainder trimmedWidth) loc (a++b) d
      (by simp only [List.length_append,ar,br]) (by rw [tape]) cr (by change 29 ≤ 34; decide)
  · exact signedSlice (off:=29) (inside:=signedPatchBlock flip) loc (a++b++c) []
      (by simp only [List.length_append,ar,br,cr]) (by rw [tape,List.append_nil]) dr (by change 34 ≤ 34; decide)

def signedValue (flip negative : Bool) (x : ℕ) : ℤ :=
  signedMagnitude (if flip then !negative else negative) x

theorem signedSerialize (flip negative : Bool) (x : ℕ) :
    serializeInteger (signedValue flip negative x) =
      signedBit flip negative x :: ((binaryDigits x).length:ℤ) :: (binaryDigits x).map Int.ofNat := by
  cases flip <;> cases negative <;>
    by_cases h : x=0 <;>
    simp [signedValue,signedMagnitude,signedBit,serializeInteger,h]

theorem signedSerialize_length (flip negative : Bool) (x : ℕ) :
    (serializeInteger (signedValue flip negative x)).length=2+bitLength (x:ℤ) := by
  have width : (binaryDigits x).length = bitLength (x:ℤ) := by
    simpa [bitLength] using binaryDigits_width x
  simp only [signedSerialize,List.length_cons,List.length_map,width]
  omega

private theorem wordPreserved {before after : Memory} {a w : ℕ}
    (h : ∀ i<w, after (a+i)=before (a+i)) :
    wordValue after a w=wordValue before a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [wordValue,wordValue,h w (by omega),ih (fun i hi => h i (by omega))]

set_option maxHeartbeats 1800000 in
-- Serialize a physical padded coefficient word and patch only its sign cell.
theorem signedAppend_run (P : Program) (pc source a w c count x B : ℕ) (m : Memory)
    (flip negative : Bool) (loc : Occurs P pc (signedAppendBlock source flip))
    (sourceLow : 64 ≤ source) (sourceHigh : source<106)
    (bankLow : 109 ≤ a) (space : x.size+2 ≤ w) (apart : a+w ≤ c)
    (cursor : m traceCursor=(c:ℤ)) (records : m traceCount=(count:ℤ))
    (sourcePtr : m source=(a:ℤ)) (width : m coeffWidth=(w:ℤ))
    (sign : m coeffSign=(if negative then 1 else 0))
    (binary : ∀ i<w, m (a+i)=0 ∨ m (a+i)=1)
    (value : wordValue m a w=(x:ℤ))
    (safe : BoundedMemory m B) (room : c+2+bitLength (x:ℤ) ≤ B) (countRoom : count+1 ≤ B) :
    let word := serializeInteger (signedValue flip negative x)
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+34,out⟩ (25+6*w+5*bitLength (x:ℤ)) B ∧
      out traceCursor=((c+word.length:ℕ):ℤ) ∧ out traceCount=((count+1:ℕ):ℤ) ∧
      (∀ j<word.length, out (c+j)=word.getD j 0) ∧ SignedAppendFrame m out c word.length := by
  let word := serializeInteger (signedValue flip negative x)
  have top : 109 ≤ c := by omega
  obtain ⟨prep,trim,append,patch⟩ := signedAppend_placement loc
  obtain ⟨p,pPath,pBank,pWidth,pCursor,pSavedR,pSavedW,prepFrame⟩ :=
    signedPrep_run P pc source a w c B m prep sourceLow sourceHigh cursor sourcePtr width safe
  have high (k : ℕ) (h : 109 ≤ k) : p k=m k :=
    prepFrame k (by change k ≠ 32;omega) (by change k ≠ 35;omega)
      (by change k ≠ 106;omega) (by change k ≠ 107;omega) (by change k ≠ 108;omega)
  have pDigits (i : ℕ) (hi : i<w) : p (a+i)=0 ∨ p (a+i)=1 := by
    rw [high (a+i) (by omega)]
    exact binary i hi
  have pValue : wordValue p a w=(x:ℤ) :=
    (wordPreserved (fun i _ => high _ (by omega))).trans value
  obtain ⟨t,tPath,tWidth,trimFrame⟩ := trimBlock_bounded P (pc+5) a w x B p trim
    (by omega) pBank pWidth pValue pDigits pPath.output (by omega)
  have tBank : t scanRemainder=(a:ℤ) :=
    (trimFrame _ (by decide) (by decide)).trans pBank
  have tHigh (k : ℕ) (h : 109 ≤ k) : t k=m k :=
    (trimFrame k (by change k ≠ 19;omega) (by change k ≠ 39;omega)).trans (high k h)
  have tDigits : PaddedBits t a x := by
    intro i hi
    rw [tHigh _ (by omega)]
    exact wordValue_digits m a w x binary value i (by omega)
  have tCursor : t traceCursor=(c:ℤ) :=
    (trimFrame _ (by decide) (by decide)).trans ((prepFrame _ (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans cursor)
  have tRecords : t traceCount=(count:ℤ) :=
    (trimFrame _ (by decide) (by decide)).trans ((prepFrame _ (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans records)
  have nWidth : bitLength (x:ℤ) ≤ w := by
    simp only [bitLength,Int.natAbs_natCast]
    exact max_le (by omega) (by omega)
  obtain ⟨u,uPath,cursor',records',digits,appendFrame⟩ :=
    traceAppend_run P (pc+12) scanRemainder trimmedWidth a x c count B t append
      (by decide) (by decide) (by omega) tBank tWidth tCursor tRecords tDigits
      (by omega) tPath.output room countRoom
  have uLow (k : ℕ) (small : 3 ≤ k) (lt : k<c) (ca : k ≠ traceCursor) (cn : k ≠ traceCount) :
      u k=t k := appendFrame k small ca cn (.inl lt)
  have bitZero : u c=0 := by
    have h := digits 0 (by simp [serializeInteger])
    simpa [serializeInteger, show ¬ (x:ℤ)<0 by exact not_lt_of_ge (Int.natCast_nonneg x)] using h
  have tSameLow (k : ℕ) (o1 : k ≠ ptr) (o2 : k ≠ trimmedWidth)
      (k32 : k ≠ scanRemainder) (k35 : k ≠ scanWidth) (k106 : k ≠ savedCursor)
      (k107 : k ≠ savedRemainder) (k108 : k ≠ savedScanWidth) : t k=m k :=
    (trimFrame k o1 o2).trans (prepFrame k k32 k35 k106 k107 k108)
  obtain ⟨out,oPath,finalSign,restoreR,restoreW,patchFrame⟩ :=
    signedPatch_run P (pc+29) c x B u flip negative patch top
      ((uLow _ (by decide) (by change 106<c;omega) (by decide) (by decide)).trans
        ((trimFrame _ (by decide) (by decide)).trans pCursor))
      ((uLow _ (by decide) (by change 39<c;omega) (by decide) (by decide)).trans tWidth)
      ((uLow _ (by decide) (by change 70<c;omega) (by decide) (by decide)).trans
        ((tSameLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sign))
      bitZero uPath.output (by omega)
  have oldLen : (serializeInteger (x:ℤ)).length=word.length := by
    rw [traceInteger_length,signedSerialize_length]
  have tJoined : BoundedPath P ⟨pc+5,p⟩ ⟨pc+12,t⟩ (2+6*w) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using tPath
  have uJoined : BoundedPath P ⟨pc+12,t⟩ ⟨pc+29,u⟩ (13+5*bitLength (x:ℤ)) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using uPath
  have oJoined : BoundedPath P ⟨pc+29,u⟩ ⟨pc+34,out⟩ 5 B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using oPath
  refine ⟨out,(((pPath.trans tJoined).trans uJoined).trans oJoined).widen (by omega),?_,?_,?_,?_⟩
  · rw [patchFrame _ (by change 65 ≠ c;omega) (by decide) (by decide),cursor',oldLen]
  · rw [patchFrame _ (by change 64 ≠ c;omega) (by decide) (by decide),records']
  · intro j hj
    cases j with
    | zero =>
      rw [signedSerialize]
      change out c=signedBit flip negative x
      exact finalSign
    | succ j =>
      rw [patchFrame _ (by omega) (by change c+(j+1) ≠ 32;omega)
        (by change c+(j+1) ≠ 35;omega), digits _ (by rwa [oldLen])]
      rw [signedSerialize]
      change (((binaryDigits x).length:ℤ)::((binaryDigits x).map Int.ofNat)).getD j 0 =
        (((binaryDigits x).length:ℤ)::((binaryDigits x).map Int.ofNat)).getD j 0
      rfl
  · intro k low noCursor noCount scratch outside
    change k < c ∨ c+word.length ≤ k at outside
    have noC : k ≠ c := by
      have len : 0<word.length := by rw [signedSerialize_length];omega
      omega
    by_cases k32 : k = scanRemainder
    · subst k
      exact restoreR.trans ((uLow _ (by decide) (by change 107<c;omega) (by decide) (by decide)).trans
        ((trimFrame _ (by decide) (by decide)).trans pSavedR))
    · by_cases k35 : k=scanWidth
      · subst k
        exact restoreW.trans ((uLow _ (by decide) (by change 108<c;omega) (by decide) (by decide)).trans
          ((trimFrame _ (by decide) (by decide)).trans pSavedW))
      · rw [patchFrame k noC k32 k35,appendFrame k low noCursor noCount (by rwa [oldLen])]
        exact tSameLow k
          (fun e => scratch (.inl e)) (fun e => scratch (.inr (.inl e))) k32 k35
          (fun e => scratch (.inr (.inr (.inl e)))) (fun e => scratch (.inr (.inr (.inr (.inl e)))))
          (fun e => scratch (.inr (.inr (.inr (.inr e)))))

end ANT.Ch4.SignedTrace


namespace ANT.Ch4.SignedTrace

open ANTLocal ANTLocal.IntRAM AdaptiveDivision
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open InverseMachine

def rowR (current : Bool) : ℕ := if current then scanDivisor else scanNumerator

def rowRWidth (current : Bool) : ℕ := if current then divisorWidth else numeratorWidth

def rowS (current : Bool) : ℕ := if current then 97 else 96

def rowT (current : Bool) : ℕ := if current then coeffCurrent else coeffPrevious

def signedRowValues (current negative : Bool) (r s t : ℕ) : List ℤ :=
  [(r:ℤ), signedValue (!current) negative s, signedValue current negative t]

def signedRowBlock (current : Bool) : Block :=
  ⟨85, fun pc => (traceAppendBlock (rowR current) (rowRWidth current)).emit pc ++
    (signedAppendBlock (rowS current) (!current)).emit (pc+17) ++
    (signedAppendBlock (rowT current) current).emit (pc+51)⟩

theorem signedRow_placement {P : Program} {pc : ℕ} {current : Bool}
    (loc : Occurs P pc (signedRowBlock current)) :
    Occurs P pc (traceAppendBlock (rowR current) (rowRWidth current)) ∧
    Occurs P (pc+17) (signedAppendBlock (rowS current) (!current)) ∧
    Occurs P (pc+51) (signedAppendBlock (rowT current) current) := by
  let a := deterministicCode ((traceAppendBlock (rowR current) (rowRWidth current)).emit pc)
  let b := deterministicCode ((signedAppendBlock (rowS current) (!current)).emit (pc+17))
  let c := deterministicCode ((signedAppendBlock (rowT current) current).emit (pc+51))
  have tape : deterministicCode ((signedRowBlock current).emit pc)=a++b++c := by
    simp only [signedRowBlock,deterministicCode,List.map_append]
    rfl
  have al : a.length=17 := rfl
  have bl : b.length=34 := rfl
  have cl : c.length=34 := rfl
  refine ⟨?_,?_,?_⟩
  · exact signedSlice (off:=0) (inside:=traceAppendBlock (rowR current) (rowRWidth current))
      loc [] (b++c) rfl (by rw [tape];simp only [a,Nat.add_zero,List.nil_append,List.append_assoc]) al (by change 17 ≤ 85; decide)
  · exact signedSlice (off:=17) (inside:=signedAppendBlock (rowS current) (!current))
      loc a c al (by rw [tape]) bl (by change 51 ≤ 85; decide)
  · exact signedSlice (off:=51) (inside:=signedAppendBlock (rowT current) current)
      loc (a++b) [] (by simp only [List.length_append,al,bl]) (by rw [tape,List.append_nil]) cl (by change 85 ≤ 85; decide)

theorem SignedAppendFrame.trans_adjacent {m u v : Memory} {c a b : ℕ}
    (first : SignedAppendFrame m u c a) (next : SignedAppendFrame u v (c+a) b) :
    SignedAppendFrame m v c (a+b) := by
  intro k low noCursor noCount noScratch outside
  exact (next k low noCursor noCount noScratch (by omega)).trans
    (first k low noCursor noCount noScratch (by omega))

theorem traceBuffer_append_signed {m out : Memory} {base firstWidth : ℕ} {past : List ℤ}
    (ready : TraceBuffer m base firstWidth past) (large : 109 ≤ base) (x : ℤ)
    (nextCount : out traceCount=((past.length+1:ℕ):ℤ))
    (nextCursor : out traceCursor=
      ((base+(past.flatMap serializeInteger).length+(serializeInteger x).length:ℕ):ℤ))
    (written : ∀ j<(serializeInteger x).length,
      out (base+(past.flatMap serializeInteger).length+j)=(serializeInteger x).getD j 0)
    (frame : SignedAppendFrame m out (base+(past.flatMap serializeInteger).length)
      (serializeInteger x).length) :
    TraceBuffer out base firstWidth (past++[x]) := by
  let before := past.flatMap serializeInteger
  let word := serializeInteger x
  have app : (past++[x]).flatMap serializeInteger=before++word := by simp [before,word]
  refine ⟨by simpa using nextCount,?_,?_,?_,?_⟩
  · rw [app,List.length_append,←Nat.add_assoc]
    exact nextCursor
  · rw [frame _ (by decide) (by decide) (by decide) (by unfold signedScratch; decide)
      (.inl (by change 66 < _;omega))]
    exact ready.start
  · rw [frame _ (by decide) (by decide) (by decide) (by unfold signedScratch; decide)
      (.inl (by change 67 < _;omega))]
    exact ready.firstWidth
  · rw [app]
    intro j hj
    by_cases keep : j<before.length
    · have low : base+j < base+(past.flatMap serializeInteger).length := Nat.add_lt_add_left keep base
      rw [frame _ (by omega) (by change base+j ≠ 65;omega) (by change base+j ≠ 64;omega)
        (by unfold signedScratch; change ¬ (base+j=19 ∨ base+j=39 ∨ base+j=106 ∨ base+j=107 ∨ base+j=108);omega)
        (.inl low),List.getD_eq_getElem?_getD,List.getElem?_append_left keep]
      exact ready.data j keep
    · rw [List.length_append] at hj
      have len : j-before.length<word.length := by omega
      rw [show base+j=base+before.length+(j-before.length) by omega,written _ len]
      conv_rhs => rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
      rfl

private theorem appendBudget {base B : ℕ} {past : List ℤ} {z : ℤ}
    (h : base+((past++[z]).flatMap serializeInteger).length ≤ B) :
    base+(past.flatMap serializeInteger).length+(serializeInteger z).length ≤ B ∧ past.length+1 ≤ B := by
  have bound := traceRows_count_le_words (past++[z])
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at bound
  constructor
  · simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,Nat.add_assoc] using h
  · omega

private theorem prefixRoom {base B : ℕ} {past suffix : List ℤ}
    (h : base+((past++suffix).flatMap serializeInteger).length ≤ B) :
    base+(past.flatMap serializeInteger).length ≤ B := by
  simp only [List.flatMap_append,List.length_append] at h
  omega

private theorem oneSigned_checkpoint (P : Program) (pc source bank w x B base firstWidth : ℕ) (m : Memory)
    (past : List ℤ) (flip negative : Bool) (loc : Occurs P pc (signedAppendBlock source flip))
    (sLow : 64 ≤ source) (sHigh : source<106) (aLow : 109 ≤ bank) (above : 109 ≤ base)
    (capacity : x.size+2 ≤ w) (apart : bank+w ≤ base)
    (word : InverseWord m source bank w (x:ℤ))
    (width : m coeffWidth=(w:ℤ)) (sign : m coeffSign=(if negative then 1 else 0))
    (safe : BoundedMemory m B) (old : TraceBuffer m base firstWidth past)
    (available : base+((past++[signedValue flip negative x]).flatMap serializeInteger).length ≤ B) :
    let written := signedValue flip negative x
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+34,out⟩ (25+6*w+5*bitLength (x:ℤ)) B ∧
      TraceBuffer out base firstWidth (past++[written]) ∧
      SignedAppendFrame m out (base+(past.flatMap serializeInteger).length) (serializeInteger written).length := by
  let c := base+(past.flatMap serializeInteger).length
  obtain ⟨room,count⟩ := appendBudget available
  rw [signedSerialize_length] at room
  obtain ⟨out,ran,atCursor,atCount,data,frame⟩ := signedAppend_run P pc source bank w c past.length x B m
    flip negative loc sLow sHigh aLow capacity (by omega) old.cursor old.count word.addr width sign
    word.bits word.value_eq safe (by dsimp [c];omega) count
  exact ⟨out,ran,traceBuffer_append_signed old above _ atCount atCursor data frame,frame⟩

private theorem lowMetadata (current : Bool) :
    (64 ≤ rowS current ∧ rowS current<106 ∧ 64 ≤ rowT current ∧ rowT current<106) ∧
    (∀ k, k=rowS current ∨ k=rowT current ∨ k=coeffWidth ∨ k=coeffSign →
      3 ≤ k ∧ k<109 ∧ k ≠ traceCursor ∧ k ≠ traceCount ∧ ¬signedScratch k) := by
  constructor
  · cases current <;> decide
  · intro k h
    rcases h with rfl|rfl|rfl|rfl <;> cases current <;> unfold signedScratch <;> decide

private theorem frame_read {m out : Memory} {c len : ℕ}
    (frame : SignedAppendFrame m out c len) (cBig : 109 ≤ c) (current : Bool)
    (k : ℕ) (reg : k=rowS current ∨ k=rowT current ∨ k=coeffWidth ∨ k=coeffSign) : out k=m k := by
  obtain ⟨low,hi,nc,nn,ns⟩ := (lowMetadata current).2 k reg
  exact frame k low nc nn ns (.inl (by omega))

private theorem frame_word {m out : Memory} {base c len a w source : ℕ} {x : ℤ}
    (frame : SignedAppendFrame m out c len) (room : base ≤ c) (high : 109 ≤ base)
    (above : 109 ≤ a) (ends : a+w ≤ base) (current : Bool)
    (src : source=rowS current ∨ source=rowT current)
    (word : InverseWord m source a w x) : InverseWord out source a w x := by
  apply inverseWord_framed word (frame_read frame (by omega) current source (by tauto))
  intro j hj
  exact frame _ (by omega) (by change a+j ≠ 65;omega) (by change a+j ≠ 64;omega)
    (by unfold signedScratch; change ¬ (a+j=19 ∨ a+j=39 ∨ a+j=106 ∨ a+j=107 ∨ a+j=108);omega)
    (.inl (by omega))

structure SignedRowReady (m : Memory) (current negative : Bool) (w r s t a b c : ℕ) : Prop where
  remainderPtr : m (rowR current)=(a:ℤ)
  remainderWidth : m (rowRWidth current)=(r.size:ℤ)
  remainderBits : PaddedBits m a r
  sWord : InverseWord m (rowS current) b w (s:ℤ)
  tWord : InverseWord m (rowT current) c w (t:ℤ)
  width : m coeffWidth=(w:ℤ)
  sign : m coeffSign=(if negative then 1 else 0)

set_option maxHeartbeats 1750000 in
/-- Append the three encoded integers of the same physical Euclidean row. -/
theorem signedRow_run (P : Program) (pc w r s t a b c B base firstWidth : ℕ) (m : Memory)
    (past : List ℤ) (current negative : Bool) (loc : Occurs P pc (signedRowBlock current))
    (ready : SignedRowReady m current negative w r s t a b c)
    (aBig : 68 ≤ a) (bBig : 109 ≤ b) (cBig : 109 ≤ c) (baseBig : 109 ≤ base)
    (rCap : r.size+2 ≤ w) (sCap : s.size+2 ≤ w) (tCap : t.size+2 ≤ w)
    (aRoom : a+w ≤ base) (bRoom : b+w ≤ base) (cRoom : c+w ≤ base)
    (safe : BoundedMemory m B) (buffer : TraceBuffer m base firstWidth past)
    (room : base+((past++signedRowValues current negative r s t).flatMap serializeInteger).length ≤ B) :
    let next := past++signedRowValues current negative r s t
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+85,out⟩ (63+27*w) B ∧
      TraceBuffer out base firstWidth next ∧
      SignedAppendFrame m out (base+(past.flatMap serializeInteger).length)
        ((signedRowValues current negative r s t).flatMap serializeInteger).length := by
  let x : ℤ := (r:ℤ)
  let y := signedValue (!current) negative s
  let z := signedValue current negative t
  let c0 := base+(past.flatMap serializeInteger).length
  let p1 := past++[x]
  let p2 := p1++[y]
  have sequence : p2++[z]=past++signedRowValues current negative r s t := by
    simp [p2,p1,x,y,z,signedRowValues,List.append_assoc]
  have room3 : base+((p2++[z]).flatMap serializeInteger).length ≤ B := by rwa [sequence]
  have room2 : base+(p2.flatMap serializeInteger).length ≤ B := prefixRoom (past:=p2) (suffix:=[z]) room3
  have room1 : base+(p1.flatMap serializeInteger).length ≤ B := prefixRoom (past:=p1) (suffix:=[y]) room2
  have rWidth : bitLength (r:ℤ) ≤ w := by
    simp only [bitLength,Int.natAbs_natCast];exact max_le (by omega) (by omega)
  have sWidth : bitLength (s:ℤ) ≤ w := by
    simp only [bitLength,Int.natAbs_natCast];exact max_le (by omega) (by omega)
  have tWidth : bitLength (t:ℤ) ≤ w := by
    simp only [bitLength,Int.natAbs_natCast];exact max_le (by omega) (by omega)
  obtain ⟨rLoc,sLoc,tLoc⟩ := signedRow_placement loc
  obtain ⟨writeR,countR⟩ := appendBudget (past:=past) (z:=x) room1
  rw [traceInteger_length] at writeR
  obtain ⟨u,first,atCursor,atCount,data,fr⟩ :=
    traceAppend_run P pc (rowR current) (rowRWidth current) a r c0 past.length B m
      rLoc (by cases current <;> decide) (by cases current <;> decide) aBig
      ready.remainderPtr ready.remainderWidth buffer.cursor buffer.count ready.remainderBits
      (by dsimp [c0];omega) safe (by dsimp [c0];omega) countR
  have frameR : SignedAppendFrame m u c0 (serializeInteger x).length :=
    fun k hk hc hn _ dst => fr k hk hc hn dst
  have bufR : TraceBuffer u base firstWidth p1 :=
    traceBuffer_append_signed buffer baseBig x atCount atCursor data frameR
  have bw : u coeffWidth=(w:ℤ) :=
    (frame_read frameR (by dsimp [c0];omega) current _ (.inr (.inr (.inl rfl)))).trans ready.width
  have sg : u coeffSign=(if negative then 1 else 0) :=
    (frame_read frameR (by dsimp [c0];omega) current _ (.inr (.inr (.inr rfl)))).trans ready.sign
  obtain ⟨limits,_⟩ := lowMetadata current
  obtain ⟨v,second,bufS,frameS⟩ := oneSigned_checkpoint P (pc+17) (rowS current) b w s B base firstWidth
    u p1 (!current) negative sLoc limits.1 limits.2.1 bBig baseBig sCap bRoom
    (frame_word frameR (by dsimp [c0];omega) baseBig bBig bRoom current (.inl rfl) ready.sWord)
    bw sg first.output bufR room2
  have ts := frame_word frameR (by dsimp [c0];omega) baseBig cBig cRoom current (.inr rfl) ready.tWord
  have vWidth : v coeffWidth=(w:ℤ) :=
    (frame_read frameS (by omega) current _ (.inr (.inr (.inl rfl)))).trans bw
  have vSign : v coeffSign=(if negative then 1 else 0) :=
    (frame_read frameS (by omega) current _ (.inr (.inr (.inr rfl)))).trans sg
  obtain ⟨out,third,bufT,frameT⟩ := oneSigned_checkpoint P (pc+51) (rowT current) c w t B base firstWidth
    v p2 current negative tLoc limits.2.2.1 limits.2.2.2 cBig baseBig tCap cRoom
    (frame_word frameS (by omega) baseBig cBig cRoom current (.inr rfl) ts)
    vWidth vSign second.output bufS room3
  have seen1 : base+(p1.flatMap serializeInteger).length=c0+(serializeInteger x).length := by
    simp [p1,c0,List.flatMap_append,Nat.add_assoc]
  have seen2 : base+(p2.flatMap serializeInteger).length=c0+((serializeInteger x).length+(serializeInteger y).length) := by
    simp [p2,p1,c0,List.flatMap_append,Nat.add_assoc]
  rw [seen1] at frameS
  rw [seen2] at frameT
  have joined := (frameR.trans_adjacent frameS).trans_adjacent frameT
  have packet : ((signedRowValues current negative r s t).flatMap serializeInteger).length =
      (serializeInteger x).length+(serializeInteger y).length+(serializeInteger z).length := by
    simp [signedRowValues,x,y,z,Nat.add_assoc]
  have second' : BoundedPath P ⟨pc+17,u⟩ ⟨pc+51,v⟩ (25+6*w+5*bitLength (s:ℤ)) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using second
  have third' : BoundedPath P ⟨pc+51,v⟩ ⟨pc+85,out⟩ (25+6*w+5*bitLength (t:ℤ)) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using third
  refine ⟨out,((first.trans second').trans third').widen (by omega),?_,?_⟩
  · rwa [sequence] at bufT
  · rwa [packet]

end ANT.Ch4.SignedTrace


namespace ANT.Ch4.SignedTrace

open ANTLocal ANTLocal.IntRAM AdaptiveDivision
open ANTLocal.RandomIntRAM (deterministicCode Instr)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def signedHeadInstructions : Program :=
  [.arithmetic .add (.direct traceStart) (.constant 1) (.direct 0),
   .arithmetic .add (.indirect 0) (.constant 0) (.direct traceInitialWidth)]

def signedHeadBlock : Block :=
  ⟨2, fun _ => signedHeadInstructions.map Instr.deterministic⟩

def signedFinishBlock : Block :=
  ⟨18, fun pc => signedHeadBlock.emit pc ++ traceFinishBlock.emit (pc+2)⟩

theorem signedFinish_placement {P : Program} {pc : ℕ}
    (loc : Occurs P pc signedFinishBlock) :
    Occurs P pc signedHeadBlock ∧ Occurs P (pc+2) traceFinishBlock := by
  let a := deterministicCode (signedHeadBlock.emit pc)
  let b := deterministicCode (traceFinishBlock.emit (pc+2))
  have tape : deterministicCode (signedFinishBlock.emit pc)=a++b := by
    simp only [signedFinishBlock,deterministicCode,List.map_append]
    rfl
  constructor
  · exact signedSlice (off:=0) (inside:=signedHeadBlock) loc [] b rfl
      (by rw [tape]; simp only [a,Nat.add_zero,List.nil_append]) rfl (by decide)
  · exact signedSlice (off:=2) (inside:=traceFinishBlock) loc a [] rfl
      (by rw [tape,List.append_nil]) rfl (by decide)

theorem signedHead_run (P : Program) (pc base width B : ℕ) (m : Memory)
    (loc : Occurs P pc signedHeadBlock) (above : 68 ≤ base) (room : base+1 ≤ B)
    (start : m traceStart=(base:ℤ)) (encoded : m (base+1)=(width:ℤ))
    (safe : BoundedMemory m B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+2,out⟩ 2 B ∧
      out traceInitialWidth=(width:ℤ) ∧ ∀ k, k ≠ 0 → k ≠ traceInitialWidth → out k=m k := by
  let z := Function.update m 0 ((base+1:ℕ):ℤ)
  let out := Function.update z traceInitialWidth (width:ℤ)
  have f0 : P.getD pc .halt=.arithmetic .add (.direct traceStart) (.constant 1) (.direct 0) :=
    loc ⟨0,by decide⟩
  have f1 : P.getD (pc+1) .halt=.arithmetic .add (.indirect 0) (.constant 0) (.direct traceInitialWidth) :=
    loc ⟨1,by decide⟩
  have p0 : Path P ⟨pc,m⟩ ⟨pc+1,z⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,start,z,Int.natCast_succ]
  have p1 : Path P ⟨pc+1,z⟩ ⟨pc+2,out⟩ 1 := by
    apply path1
    rw [step,f1]
    have atZero : z 0=((base+1:ℕ):ℤ) := by simp [z]
    have atBase : z (base+1)=(width:ℤ) := by
      simpa only [z,Function.update_of_ne (show base+1≠0 by omega)] using encoded
    have nonnegative : (0:ℤ) ≤ (base:ℤ)+1 := by omega
    simp [ANTLocal.IntRAM.read,address,arithmetic,atZero,atBase,out,nonnegative,
      Int.natCast_nonneg,Int.toNat_natCast]
  have zSafe : BoundedMemory z B := safe.write (by simpa only [Int.natAbs_natCast] using room)
  have outSafe : BoundedMemory out B := zSafe.write (by rw [←encoded]; exact safe _)
  refine ⟨out,(BoundedPath.single p0 safe zSafe).trans (BoundedPath.single p1 zSafe outSafe),?_,?_⟩
  · simp [out]
  · intro k o1 o2
    simp only [out,z,Function.update_of_ne o1,Function.update_of_ne o2]

/-- Drain the canonical signed rows, reloading the first width from the staged tape. -/
theorem signedFinish_run (P : Program) (pc base priorWidth width B : ℕ) (rows tail : List ℤ) (m : Memory)
    (loc : Occurs P pc signedFinishBlock) (above : 68 ≤ base)
    (buffer : TraceBuffer m base priorWidth rows)
    (layout : rows.flatMap serializeInteger=0::(width:ℤ)::tail)
    (safe : BoundedMemory m B) (room : base+2+tail.length+1 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+18,out⟩ (14+5*tail.length) B ∧ outputMatches out rows := by
  obtain ⟨head,finish⟩ := signedFinish_placement loc
  have second := buffer.data 1 (by rw [layout]; simp)
  rw [layout] at second
  change m (base+1)=(width:ℤ) at second
  obtain ⟨z,reload,written,frame⟩ :=
    signedHead_run P pc base width B m head above (by omega) buffer.start second safe
  have start : z traceStart=(base:ℤ) :=
    (frame _ (by decide) (by decide)).trans buffer.start
  have count : z traceCount=(rows.length:ℤ) :=
    (frame _ (by decide) (by decide)).trans buffer.count
  have startCursor : z traceCursor=((base+2+tail.length:ℕ):ℤ) := by
    rw [frame _ (by decide) (by decide),buffer.cursor,layout]
    simp only [List.length_cons]
    congr 1
    omega
  have contents : ∀ j<tail.length, z (base+2+j)=tail.getD j 0 := by
    intro j hj
    have bound : 2+j < (rows.flatMap serializeInteger).length := by
      rw [layout]
      simp only [List.length_cons]
      omega
    have h := buffer.data (2+j) bound
    rw [layout,←Nat.add_assoc,Nat.add_comm 2 j] at h
    change m (base+2+j)=tail.getD j 0 at h
    rw [frame _ (by omega) (by change base+2+j ≠ 67;omega),h]
  obtain ⟨out,drain,data⟩ := traceFinish_run P (pc+2) base rows.length width B tail z
    finish above start count written startCursor contents reload.output room
  have both : BoundedPath P ⟨pc,m⟩ ⟨pc+18,out⟩ (14+5*tail.length) B := by
    simpa only [←Nat.add_assoc,Nat.reduceAdd] using reload.trans drain
  refine ⟨out,both,?_⟩
  intro j hj
  simp only [serialize,layout,List.length_cons] at hj ⊢
  exact data j (by omega)

theorem canonicalHead (r : ℕ) (rest : List ℤ) :
    (((r:ℤ)::rest).flatMap serializeInteger) =
      0::(bitLength (r:ℤ):ℤ)::((binaryDigits r).map Int.ofNat ++ rest.flatMap serializeInteger) := by
  have nonneg : ¬ (r:ℤ)<0 := not_lt_of_ge (Int.natCast_nonneg r)
  simp [serializeInteger,nonneg,binaryDigits_width,bitLength]

end ANT.Ch4.SignedTrace


namespace ANT.Ch4.SignedTrace

open ANTLocal.IntRAM AdaptiveDivision InverseMachine ExtendedMachine ExtendedEuclid

theorem signedRowValues_previous (c : PairedCoefficients) (x : ℕ) :
    signedRowValues false c.negative x c.sPrev c.tPrev = rowEntries (c.previousRow x) := by
  rfl

theorem signedRowValues_current (c : PairedCoefficients) (d : ℕ) :
    signedRowValues true c.negative d c.sCurr c.tCurr = rowEntries (c.currentRow d) := by
  rfl

theorem previousReady {m : Memory} {a b u x d s1 s2 s3 t1 t2 t3 W : ℕ}
    {c : PairedCoefficients} (rem : RoundReady m a b u x d)
    (s : SecondCoefficientState m s1 s2 s3 W c.sPrev c.sCurr c.negative)
    (t : CoefficientState m t1 t2 t3 W c.tPrev c.tCurr c.negative) :
    SignedRowReady m false c.negative W x c.sPrev c.tPrev u s1 t1 :=
  ⟨rem.numPtr,rem.numWidth,rem.numerator,⟨s.previous,s.previousBits,s.previousValue⟩,
    ⟨t.previous,t.previousBits,t.previousValue⟩,t.width,t.sign⟩

theorem currentReady {m : Memory} {a b u x d s1 s2 s3 t1 t2 t3 W : ℕ}
    {c : PairedCoefficients} (rem : RoundReady m a b u x d)
    (s : SecondCoefficientState m s1 s2 s3 W c.sPrev c.sCurr c.negative)
    (t : CoefficientState m t1 t2 t3 W c.tPrev c.tCurr c.negative) :
    SignedRowReady m true c.negative W d c.sCurr c.tCurr b s2 t2 :=
  ⟨rem.divPtr,rem.divWidth,rem.divisor,⟨s.current,s.currentBits,s.currentValue⟩,
    ⟨t.current,t.currentBits,t.currentValue⟩,t.width,t.sign⟩

theorem SignedAppendFrame.control {m out : Memory} {cursor width : ℕ}
    (h : SignedAppendFrame m out cursor width) (cursorBig : 109 ≤ cursor) (i : ℕ)
    (low : 64 ≤ i) (high : i < 106) (n1 : i ≠ traceCursor) (n2 : i ≠ traceCount) : out i=m i :=
  h i (by omega) n1 n2
    (by unfold signedScratch; change ¬(i=19 ∨ i=39 ∨ i=106 ∨ i=107 ∨ i=108); omega)
    (.inl (by omega))

theorem SignedAppendFrame.bank {m out : Memory} {cursor width : ℕ}
    (h : SignedAppendFrame m out cursor width) (i : ℕ) (low : 109 ≤ i) (hi : i < cursor) :
    out i=m i :=
  h i (by omega) (by change i ≠ 65;omega) (by change i ≠ 64;omega)
    (by unfold signedScratch; change ¬(i=19 ∨ i=39 ∨ i=106 ∨ i=107 ∨ i=108); omega) (.inl hi)

theorem SignedAppendFrame.roundReady {m out : Memory} {cursor width a b u x d : ℕ}
    (h : SignedAppendFrame m out cursor width) (cursorBig : 109 ≤ cursor)
    (old : RoundReady m a b u x d) (bBig : 109 ≤ b) (uBig : 109 ≤ u)
    (bEnd : b+d.size+2 ≤ cursor) (uEnd : u+x.size+2 ≤ cursor) : RoundReady out a b u x d := by
  have low : ∀ i ∈ [scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth], out i=m i := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      exact h _ (by decide) (by decide) (by decide) (by unfold signedScratch;decide)
        (.inl (by
          first | change 32 < cursor | change 33 < cursor | change 34 < cursor |
            change 40 < cursor | change 41 < cursor
          omega))
  refine ⟨(low _ (by simp)).trans old.remPtr,(low _ (by simp)).trans old.divPtr,
    (low _ (by simp)).trans old.numPtr,(low _ (by simp)).trans old.numWidth,
    (low _ (by simp)).trans old.divWidth,?_,?_⟩
  · intro i hi
    rw [h.bank _ (by omega) (by omega)]
    exact old.numerator i hi
  · intro i hi
    rw [h.bank _ (by omega) (by omega)]
    exact old.divisor i hi

theorem SignedAppendFrame.firstCoefficient {m out : Memory} {cursor width p b a W u v : ℕ} {negative : Bool}
    (h : SignedAppendFrame m out cursor width) (cursorBig : 109 ≤ cursor)
    (old : CoefficientState m p b a W u v negative)
    (pBig : 109 ≤ p) (bBig : 109 ≤ b) (aBig : 109 ≤ a)
    (pEnd : p+W ≤ cursor) (bEnd : b+W ≤ cursor) (aEnd : a+W ≤ cursor) :
    CoefficientState out p b a W u v negative := by
  apply old.transport
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      exact h.control cursorBig _ (by decide) (by decide) (by decide) (by decide)
  · intro i hi; exact h.bank _ (by omega) (by omega)
  · intro i hi; exact h.bank _ (by omega) (by omega)
  · intro i hi; exact h.bank _ (by omega) (by omega)

theorem SignedAppendFrame.secondCoefficient {m out : Memory} {cursor width p b a W u v : ℕ}
    {negative : Bool} (h : SignedAppendFrame m out cursor width) (cursorBig : 109 ≤ cursor)
    (old : SecondCoefficientState m p b a W u v negative)
    (pBig : 109 ≤ p) (bBig : 109 ≤ b) (aBig : 109 ≤ a)
    (pEnd : p+W ≤ cursor) (bEnd : b+W ≤ cursor) (aEnd : a+W ≤ cursor) :
    SecondCoefficientState out p b a W u v negative := by
  apply old.transport
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      exact h.control cursorBig _ (by decide) (by decide) (by decide) (by decide)
  · intro i hi; exact h.bank _ (by omega) (by omega)
  · intro i hi; exact h.bank _ (by omega) (by omega)
  · intro i hi; exact h.bank _ (by omega) (by omega)

theorem SignedAppendFrame.binaryHeap {m out : Memory} {cursor width stop : ℕ}
    (h : SignedAppendFrame m out cursor width) (room : stop ≤ cursor)
    (old : StoreSafety.BinaryHeap stop m) : StoreSafety.BinaryHeap stop out := by
  intro i low hi
  rw [h.bank _ (by omega) (by omega)]
  exact old i low hi

end ANT.Ch4.SignedTrace


namespace ANT.Ch4.ExtendedEuclid

open ANTLocal.IntRAM AdaptiveDivision AdaptiveDivision.StoreSafety InverseMachine
open ExtendedMachine SignedTrace

theorem CoreState.afterSignedRow {m out : Memory} {x d W B cursor count : ℕ} {r t s : WordTriple}
    {c : PairedCoefficients} (old : CoreState m x d W B r t s c)
    (frame : SignedAppendFrame m out cursor count) (large : 259+15*W ≤ cursor)
    (order : d≤x) (width : x.size+2≤W) (safe : StoreBound B out) :
    CoreState out x d W B r t s c := by
  apply old.transported order width _ _ safe
  · intro i hi
    have same (k : ℕ) (low : 32 ≤ k) (upper : k<106) (nc : k≠traceCursor)
        (nn : k≠traceCount) (nw : k≠trimmedWidth) : out k=m k :=
      frame k (by omega) nc nn (by
        unfold signedScratch
        change k≠39 at nw
        change ¬(k=19 ∨ k=39 ∨ k=106 ∨ k=107 ∨ k=108)
        omega) (.inl (by omega))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact same _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i low high
    exact frame.bank _ (by omega) (by omega)

end ANT.Ch4.ExtendedEuclid


namespace ANT.Ch4.ExtendedEuclid

open ANTLocal.IntRAM InverseMachine ExtendedMachine SignedTrace
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety

theorem appendPrevious_run (P : Program) (pc x d W B base head A : ℕ) (m : Memory)
    (r t s : WordTriple) (c : PairedCoefficients) (past : List ℤ)
    (loc : Occurs P pc (signedRowBlock false)) (old : CoreState m x d W B r t s c)
    (buffer : TraceBuffer m base head past) (order : d ≤ x) (xWidth : x.size+2 ≤ W)
    (width : A.size+2 ≤ W) (mag : MagnitudesLE A c) (large : 259+15*W ≤ base)
    (space : base+((past++rowEntries (c.previousRow x)).flatMap serializeInteger).length ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+85,out⟩ (63+27*W) B ∧
      CoreState out x d W B r t s c ∧ TraceBuffer out base head (past++rowEntries (c.previousRow x)) ∧
      SignedAppendFrame m out (base+(past.flatMap serializeInteger).length) (rowCells (c.previousRow x)).length := by
  have swid := Nat.size_le_size mag.1
  have twid := Nat.size_le_size mag.2.2.1
  have rp := old.window.uLo
  have rend := old.window.uHi
  have sp := old.sBanks.prevLo
  have send := old.sBanks.prevHi
  have tp := old.tBanks.prevLo
  have tend := old.tBanks.prevHi
  rw [←signedRowValues_previous] at space
  obtain ⟨out,ran,buf,frame⟩ := signedRow_run P pc W x c.sPrev c.tPrev
    r.previous s.previous t.previous B base head m past false c.negative loc
    (previousReady old.ready old.sState old.tState)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) old.safe buffer space
  have kept := old.afterSignedRow frame (by omega) order xWidth ran.output
  rw [signedRowValues_previous] at buf frame
  exact ⟨out,ran,kept,buf,frame⟩

theorem appendCurrent_run (P : Program) (pc x d W B base head A : ℕ) (m : Memory)
    (r t s : WordTriple) (c : PairedCoefficients) (past : List ℤ)
    (loc : Occurs P pc (signedRowBlock true)) (old : CoreState m x d W B r t s c)
    (buffer : TraceBuffer m base head past) (order : d ≤ x) (xWidth : x.size+2 ≤ W)
    (width : A.size+2 ≤ W) (mag : MagnitudesLE A c) (large : 259+15*W ≤ base)
    (space : base+((past++rowEntries (c.currentRow d)).flatMap serializeInteger).length ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+85,out⟩ (63+27*W) B ∧
      CoreState out x d W B r t s c ∧ TraceBuffer out base head (past++rowEntries (c.currentRow d)) := by
  have dwid := Nat.size_le_size order
  have swid := Nat.size_le_size mag.2.1
  have twid := Nat.size_le_size mag.2.2.2
  have rp := old.window.bLo
  have rend := old.window.bHi
  have sp := old.sBanks.curLo
  have send := old.sBanks.curHi
  have tp := old.tBanks.curLo
  have tend := old.tBanks.curHi
  rw [←signedRowValues_current] at space
  obtain ⟨out,ran,buf,frame⟩ := signedRow_run P pc W d c.sCurr c.tCurr
    r.current s.current t.current B base head m past true c.negative loc
    (currentReady old.ready old.sState old.tState)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) old.safe buffer space
  rw [signedRowValues_current] at buf
  exact ⟨out,ran,old.afterSignedRow frame (by omega) order (by omega) ran.output,buf⟩

end ANT.Ch4.ExtendedEuclid

end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety
open InverseMachine

/-- Read either all rows, including the final zero row, or just the last
nonzero row and its two signed Bézout coefficients. -/
def extendedEuclidOutput (trace : Bool) (a b : ℕ) : List ℤ :=
  if trace then Euclid.triples a b
  else let r := Euclid.result a b; [(r.r:ℤ),r.s,r.t]

def zeroTrailing (trace : Bool) : List ℤ :=
  if trace then [1,0,0,0,1] else [1,0]

def zeroWords (trace : Bool) : List ℤ :=
  (zeroTrailing trace).flatMap serializeInteger

theorem extendedEuclidOutput_zero (trace : Bool) (a : ℕ) :
    extendedEuclidOutput trace a 0 = (a:ℤ)::zeroTrailing trace := by
  cases trace <;>
    simp [extendedEuclidOutput,zeroTrailing,Euclid.triples,Euclid.result,Euclid.divisions,
      Euclid.row,Euclid.trace]

/-- Fill a contiguous literal suffix from the address in r0. In the
zero-divisor branch this suffix starts just beyond the input's first field. -/
def storeLiterals : List ℤ → Program
  | [] => []
  | z::zs =>
    .arithmetic .add (.constant z) (.constant 0) (.indirect 0) ::
      .arithmetic .add (.direct 0) (.constant 1) (.direct 0) :: storeLiterals zs

private theorem storeLiterals_run (P : Program) (pc base B : ℕ) (xs : List ℤ) (m : Memory)
    (code : ∀ i < 2*xs.length, P.getD (pc+i) .halt = (storeLiterals xs).getD i .halt)
    (cursor : m 0 = (base:ℤ)) (lo : 1 ≤ base) (room : base+xs.length ≤ B)
    (small : ∀ z ∈ xs, z.natAbs ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+2*xs.length,out⟩ (2*xs.length) B ∧
      (∀ i < xs.length, out (base+i)=xs.getD i 0) ∧ ∀ i < base, i≠0 → out i=m i := by
  induction xs generalizing base pc m with
  | nil =>
    refine ⟨m,?_,by simp,fun _ _ _ => rfl⟩
    refine ⟨0,by simp,by simp [run],?_⟩
    intro t ht s h
    have z : t=0 := by simpa using ht
    subst t
    have same : ⟨pc,m⟩=s := Option.some.inj h
    subst s
    exact safe
  | cons x xs ih =>
    let s := Function.update m base x
    let t := Function.update s 0 ((base+1:ℕ):ℤ)
    have c0 : P.getD pc .halt = .arithmetic .add (.constant x) (.constant 0) (.indirect 0) := by
      have h := code 0 (by simp)
      simpa [Nat.add_zero,storeLiterals] using h
    have c1 : P.getD (pc+1) .halt = .arithmetic .add (.direct 0) (.constant 1) (.direct 0) :=
      code 1 (by simp; omega)
    have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B :=
      registerWrite_path c0 rfl rfl (by simp [arithmetic]) (by rw [address,cursor]; simp)
        safe (small x (by simp))
    have same : s 0=(base:ℤ) := (Function.update_of_ne (by omega : 0≠base) _ _).trans cursor
    have second : BoundedPath P ⟨pc+1,s⟩ ⟨pc+2,t⟩ 1 B := by
      apply registerWrite_path c1 (x:=base) (y:=1) (i:=0) (m:=s) (z:=((base+1:ℕ):ℤ))
      · exact congrArg some same
      · rfl
      · simp [arithmetic]
      · rfl
      · exact boundedPath_final first
      · simpa only [Int.natAbs_natCast] using (show base+1≤B from by simp at room; omega)
    have restCode (i : ℕ) (hi : i < 2*xs.length) :
        P.getD (pc+2+i) .halt=(storeLiterals xs).getD i .halt := by
      have h := code (2+i) (by simp; omega)
      have skip : (storeLiterals (x::xs)).getD (2+i) .halt = (storeLiterals xs).getD i .halt := by
        rw [show 2+i=(i+1)+1 by omega]
        rfl
      rw [skip] at h
      simpa only [Nat.add_assoc] using h
    obtain ⟨out,rest,word,frame⟩ := ih (pc+2) (base+1) t restCode
      (by simp [t]) (by omega) (by simp at room;omega) (fun z hz => small z (by simp [hz]))
      (boundedPath_final second)
    have loc : pc+2+2*xs.length=pc+2*(x::xs).length := by simp;omega
    have ticks : 1+(1+2*xs.length)=2*(x::xs).length := by simp;omega
    refine ⟨out,?_,?_,?_⟩
    · rw [← loc,← ticks]
      exact boundedPath_trans first (boundedPath_trans second rest)
    · intro i hi
      cases i with
      | zero =>
        have stay := frame base (by omega) (by omega)
        simpa [t,s,Function.update_of_ne (by omega : base≠0)] using stay
      | succ i =>
        have h := word i (by simpa using hi)
        simpa only [List.getD_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using h
    · intro i hi off
      rw [frame i (by omega) off]
      simp only [t,s,Function.update_of_ne off,Function.update_of_ne (by omega : i≠base)]

def restoreAddress (trace : Bool) : ℕ := 7+2*(zeroWords trace).length

def extendedGuard (trace : Bool) : Program :=
  [.arithmetic .add (.direct 2) (.constant 4) (.direct 0),
   .branch .ne (.indirect 0) (.constant 1) (restoreAddress trace),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .branch .ne (.indirect 0) (.constant 0) (restoreAddress trace),
   .arithmetic .add (.direct 2) (.constant 3) (.direct 0)] ++
  storeLiterals (zeroWords trace) ++
  [.arithmetic .add (.constant (if trace then 6 else 3)) (.constant 0) (.direct 0), .halt,
   .arithmetic .add (.constant 2) (.constant 0) (.direct 0)]

def guardedExtendedEuclid (trace : Bool) (body : Program) : Program :=
  extendedGuard trace ++ body.map (euclidRelocate (restoreAddress trace+1))

private theorem extendedGuard_length (trace : Bool) :
    (extendedGuard trace).length=restoreAddress trace+1 := by cases trace <;> rfl

private theorem extendedGuard_fetch (trace : Bool) (body : Program) (pc : ℕ) :
    (guardedExtendedEuclid trace body).getD (restoreAddress trace+1+pc) .halt =
      euclidRelocate (restoreAddress trace+1) (body.getD pc .halt) := by
  have len := extendedGuard_length trace
  have high : (extendedGuard trace).length ≤ restoreAddress trace+1+pc := by rw [len];omega
  rw [guardedExtendedEuclid,List.getD_eq_getElem?_getD,List.getElem?_append_right high,
    len,Nat.add_sub_cancel_left,List.getElem?_map,List.getD_eq_getElem?_getD]
  cases body[pc]? <;> rfl

private theorem extendedGuard_step_placed (trace : Bool) (body : Program) (s : State) :
    step (guardedExtendedEuclid trace body) (euclidPlace (restoreAddress trace+1) s) =
      (step body s).map (euclidPlace (restoreAddress trace+1)) := by
  rw [step,step]
  change (match (guardedExtendedEuclid trace body).getD (restoreAddress trace+1+s.pc) .halt with
    | .halt => _
    | .arithmetic _ _ _ _ => _
    | .branch _ _ _ _ => _) = _
  rw [extendedGuard_fetch]
  cases h : body.getD s.pc .halt with
  | halt => rfl
  | arithmetic op a b dest =>
    simp only [euclidRelocate,euclidPlace]
    cases ha : read s.memory a <;> simp [ha]
    case some x =>
      cases hb : read s.memory b <;> simp [hb]
      case some y =>
        cases hv : arithmetic op x y <;> simp [hv]
        case some v => cases hd : address s.memory dest <;> simp [euclidPlace,Nat.add_assoc]
  | branch op a b dest =>
    simp only [euclidRelocate,euclidPlace]
    cases ha : read s.memory a <;> simp [ha]
    case some x =>
      cases hb : read s.memory b <;> simp [hb]
      case some y =>
        cases c : comparison op x y <;> simp [euclidPlace,Nat.add_assoc]

private theorem extendedGuard_run_placed (trace : Bool) (body : Program) (s : State) (f : ℕ) :
    run (guardedExtendedEuclid trace body) (euclidPlace (restoreAddress trace+1) s) f =
      (run body s f).map (euclidPlace (restoreAddress trace+1)) := by
  induction f with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih]
    cases run body s n <;> simp [extendedGuard_step_placed]

private theorem guard_literal_position (trace : Bool) (body : Program) (i : ℕ)
    (hi : i < 2*(zeroWords trace).length) :
    (guardedExtendedEuclid trace body).getD (5+i) .halt =
      (storeLiterals (zeroWords trace)).getD i .halt := by
  cases trace with
  | false =>
    have small : i<12 := hi
    interval_cases i <;> rfl
  | true =>
    have small : i<30 := hi
    interval_cases i <;> rfl

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety
open InverseMachine

private theorem eea_single_cap (P : Program) (s t : State) (B : ℕ)
    (next : step P s=some t) (initial : ∀ j, (s.memory j).natAbs≤B)
    (final : ∀ j, (t.memory j).natAbs≤B) :
    CellLimit P s 1 B := by
  intro e he u eq j
  interval_cases e
  · simp only [run, Option.some.injEq] at eq
    exact eq ▸ initial j
  · rw [show (1:ℕ)=0+1 from rfl,run,run] at eq
    have h : t=u := by simpa [next] using eq
    exact h ▸ final j

set_option maxHeartbeats 1300000 in
theorem extendedGuard_dispatch (trace : Bool) (body : Program) (a b : ℕ) :
    let P := guardedExtendedEuclid trace body
    let input := EuclidInput a b
    let ini : State := ⟨0,inputMemory input⟩
    ∃ fuel fin, fuel≤5 ∧
      run P ini fuel=some ⟨if b=0 then 4 else restoreAddress trace+1,fin⟩ ∧
      CellLimit P ini fuel ((serialize input).length+1) ∧
      (if b=0 then fin 0=(((binaryDigits a).length+5:ℕ):ℤ) ∧
        (∀ i, i≠0 → fin i=(inputMemory input) i) else fin=inputMemory input) := by
  let P := guardedExtendedEuclid trace body
  let I := EuclidInput a b
  let m := inputMemory I
  let B := (serialize I).length+1
  let ini : State := ⟨0,m⟩
  let al := (binaryDigits a).length
  let bl := (binaryDigits b).length
  let bit := (binaryDigits b).getD 0 0
  obtain ⟨m0,m2,mw,mb⟩ := euclidInput_metadata a b
  have m0 : m 0=2 := m0
  have m2 : m 2=(al:ℤ) := m2
  have mw : m (al+4)=(bl:ℤ) := mw
  have mb : m (al+5)=(bit:ℤ) := mb
  have n : B=al+bl+6 := by
    change (serialize I).length+1=_
    rw [euclidInput_len]
  have cap0 : ∀ j, (m j).natAbs≤B := euclid_input_cap a b
  let m1 := Function.update m 0 ((al+4:ℕ):ℤ)
  let m2' := Function.update m1 0 ((al+5:ℕ):ℤ)
  have cap1 : ∀ j, (m1 j).natAbs≤B := list_update_limit cap0 (by
    simp only [Int.natAbs_natCast]; omega)
  have cap2 : ∀ j, (m2' j).natAbs≤B := list_update_limit cap1 (by
    simp only [Int.natAbs_natCast]; omega)
  have f0 : P.getD 0 .halt=.arithmetic .add (.direct 2) (.constant 4) (.direct 0) := by cases trace <;> rfl
  have f1 : P.getD 1 .halt=.branch .ne (.indirect 0) (.constant 1) (restoreAddress trace) := by cases trace <;> rfl
  have f2 : P.getD 2 .halt=.arithmetic .add (.direct 0) (.constant 1) (.direct 0) := by cases trace <;> rfl
  have f3 : P.getD 3 .halt=.branch .ne (.indirect 0) (.constant 0) (restoreAddress trace) := by cases trace <;> rfl
  have f6 : P.getD (restoreAddress trace) .halt=.arithmetic .add (.constant 2) (.constant 0) (.direct 0) := by
    cases trace <;> rfl
  have s0 : step P ini=some ⟨1,m1⟩ := by
    change step P ⟨0,m⟩=_
    rw [step,f0]
    simp [IntRAM.read,address,arithmetic,m1,m2]
  have s1 : step P ⟨1,m1⟩=some ⟨if bl=1 then 2 else restoreAddress trace,m1⟩ := by
    rw [step,f1]
    have dif : al+4≠0 := by omega
    have nonneg : 0≤((al+4:ℕ):ℤ) := Int.natCast_nonneg _
    have load : IntRAM.read m1 (.indirect 0)=some (bl:ℤ) := by
      change (if 0≤m1 0 then some (m1 (m1 0).toNat) else none)=_
      rw [show m1 0=((al+4:ℕ):ℤ) by simp [m1],if_pos nonneg,Int.toNat_natCast]
      simp [m1,Function.update_of_ne dif,mw]
    change (IntRAM.read m1 (.indirect 0)).bind (fun v =>
      some (⟨if comparison .ne v 1 then restoreAddress trace else 2,m1⟩ : State)) = _
    rw [load]
    simp [comparison]
  have r1 : run P ini 1=some ⟨1,m1⟩ := s0
  have cap11 : CellLimit P ini 1 B := eea_single_cap _ _ _ _ s0 cap0 cap1
  have r2 : run P ini 2=some ⟨if bl=1 then 2 else restoreAddress trace,m1⟩ := nextEuclid r1 s1
  have cap22 : CellLimit P ini 2 B := cellLimit_append r1 cap11
    (eea_single_cap _ _ _ _ s1 cap1 cap1)
  have restore {z : ℤ} : step P ⟨restoreAddress trace,Function.update m 0 z⟩=some ⟨restoreAddress trace+1,m⟩ := by
    rw [step,f6]
    have h : Function.update m 0 2 = m := by nth_rw 1 [← m0]; exact Function.update_eq_self _ _
    simp [IntRAM.read,address,arithmetic,h,Function.update_idem]
  by_cases wide : bl≠1
  · have bz : b≠0 := by intro e; subst b; exact wide (by decide)
    rw [if_neg wide] at r2
    have s := (restore (z:=((al+4:ℕ):ℤ)))
    have u := nextEuclid r2 s
    have lim := cellLimit_append r2 cap22 (eea_single_cap _ _ _ _ s cap1 cap0)
    exact ⟨3,m,by decide,by simpa only [if_neg bz] using u,lim,by rw [if_neg bz]⟩
  · have width : bl=1 := by simpa using wide
    rw [if_pos width] at r2
    have s2 : step P ⟨2,m1⟩=some ⟨3,m2'⟩ := by
      rw [step,f2]
      simp [IntRAM.read,address,arithmetic,m1,m2'] <;> ring_nf
    have r3 := nextEuclid r2 s2
    have limit3 := cellLimit_append r2 cap22 (eea_single_cap _ _ _ _ s2 cap1 cap2)
    have s3 : step P ⟨3,m2'⟩=some ⟨if bit=0 then 4 else restoreAddress trace,m2'⟩ := by
      rw [step,f3]
      have dif : al+5≠0 := by omega
      have nonneg : 0≤((al+5:ℕ):ℤ) := Int.natCast_nonneg _
      have load : IntRAM.read m2' (.indirect 0)=some (bit:ℤ) := by
        change (if 0≤m2' 0 then some (m2' (m2' 0).toNat) else none)=_
        rw [show m2' 0=((al+5:ℕ):ℤ) by simp [m2'],if_pos nonneg,Int.toNat_natCast]
        simp [m2',m1,Function.update_of_ne dif,mb]
      change (IntRAM.read m2' (.indirect 0)).bind (fun v =>
        some (⟨if comparison .ne v 0 then restoreAddress trace else 4,m2'⟩ : State)) = _
      rw [load]
      simp [comparison]
    have r4 := nextEuclid r3 s3
    have limit4 := cellLimit_append r3 limit3 (eea_single_cap _ _ _ _ s3 cap2 cap2)
    by_cases bz : b=0
    · have bit0 : bit=0 := ((euclid_zero_encoding b).mpr bz).2
      rw [if_pos bit0] at r4
      refine ⟨4,m2',by decide,?_,limit4,?_⟩
      · simpa only [if_pos bz] using r4
      · rw [if_pos bz]
        exact ⟨by simp only [m2',Function.update_self,al],
          fun i hi => by simp only [m2',m1,Function.update_of_ne hi,m,I]⟩
    · have bn : bit≠0 := fun j => bz ((euclid_zero_encoding b).mp ⟨width,j⟩)
      rw [if_neg bn] at r4
      have same : m2'=Function.update m 0 ((al+5:ℕ):ℤ) := Function.update_idem ..
      have tail : step P ⟨restoreAddress trace,m2'⟩=some ⟨restoreAddress trace+1,m⟩ := by rw [same]; exact restore
      refine ⟨5,m,le_rfl,?_,cellLimit_append r4 limit4 (eea_single_cap _ _ _ _ tail cap2 cap0),?_⟩
      · simpa only [if_neg bz] using nextEuclid r4 tail
      · rw [if_neg bz]

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety
open InverseMachine

private theorem output_zero_suffix (trace : Bool) (a : ℕ) (m : Memory)
    (head : m 0 = (if trace then 6 else 3))
    (preserved : ∀ i < (binaryDigits a).length+3, i≠0 →
      m i = inputMemory (EuclidInput a 0) i)
    (suffix : ∀ i < (zeroWords trace).length,
      m ((binaryDigits a).length+3+i) = (zeroWords trace).getD i 0) :
    outputMatches m (extendedEuclidOutput trace a 0) := by
  let al := (binaryDigits a).length
  let A := serializeInteger (a:ℤ)
  let label : ℤ := if trace then 6 else 3
  let dest := [label] ++ A
  let source := [2] ++ A
  have ml : dest.length=al+3 := by
    simp [dest,A,al,serializeInteger,Nat.add_comm,Nat.add_left_comm] <;> omega
  have sl : source.length=al+3 := by
    simp [source,A,al,serializeInteger,Nat.add_comm,Nat.add_left_comm] <;> omega
  have expected : serialize (extendedEuclidOutput trace a 0) = dest ++ zeroWords trace := by
    rw [extendedEuclidOutput_zero]
    cases trace <;> simp [serialize,zeroTrailing,zeroWords,dest,A,label,List.append_assoc]
  have before : serialize (EuclidInput a 0) = source ++ serializeInteger 0 := by
    simp [serialize,EuclidInput,source,A]
  intro j hj
  rw [expected] at hj ⊢
  by_cases little : j<al+3
  · by_cases zero : j=0
    · subst j
      exact head
    · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : j<dest.length)]
      rw [preserved j little zero]
      unfold inputMemory
      rw [before,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : j<source.length)]
      cases j with
      | zero => contradiction
      | succ j => rfl
  · have i : j = al+3+(j-(al+3)) := by omega
    have hi : j-(al+3)<(zeroWords trace).length := by
      simp only [List.length_append,ml] at hj
      omega
    conv_lhs => rw [i]
    rw [suffix _ hi]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : dest.length≤j),ml]

private theorem complete_zero_branch (trace : Bool) (body : Program) (a B : ℕ)
    (m : Memory)
    (frame : ∀ j, j≠0 → m j=inputMemory (EuclidInput a 0) j)
    (safe : StoreBound B m) (room : (binaryDigits a).length+20≤B) :
    let P := guardedExtendedEuclid trace body
    ∃ out, BoundedPath P ⟨4,m⟩ ⟨restoreAddress trace-1,out⟩ 32 B ∧
      P.getD (restoreAddress trace-1) .halt=.halt ∧
      outputMatches out (extendedEuclidOutput trace a 0) := by
  let P := guardedExtendedEuclid trace body
  let al := (binaryDigits a).length
  let q := zeroWords trace
  let start := al+3
  let s := Function.update m 0 (start:ℤ)
  have enter : P.getD 4 .halt=.arithmetic .add (.direct 2) (.constant 3) (.direct 0) := by
    cases trace <;> rfl
  have first : BoundedPath P ⟨4,m⟩ ⟨5,s⟩ 1 B := by
    apply registerWrite_path enter (i:=0) (m:=m) (x:=(al:ℤ)) (y:=3) (z:=(start:ℤ))
    · exact congrArg some ((frame 2 (by decide)).trans (euclidInput_metadata a 0).2.1)
    · rfl
    · simp [arithmetic,start]
    · rfl
    · exact safe
    · simp only [Int.natAbs_natCast]
      dsimp [start,al]
      omega
  have length : q.length≤15 := by cases trace <;> decide
  have small : ∀ z∈q, z.natAbs≤B := by
    have bits : ∀ z∈q, z.natAbs≤1 := by cases trace <;> decide
    intro z hz
    exact (bits z hz).trans (by omega)
  have finish : P.getD (5+2*q.length) .halt =
      .arithmetic .add (.constant (if trace then 6 else 3)) (.constant 0) (.direct 0) := by
    cases trace <;> rfl
  obtain ⟨v,written,words,old⟩ := storeLiterals_run P 5 start B q s
    (guard_literal_position trace body) (by simp [s]) (by dsimp [start];omega)
    (by dsimp [start,al];omega) small (boundedPath_final first)
  let out := Function.update v 0 (if trace then 6 else 3)
  have last : BoundedPath P ⟨5+2*q.length,v⟩ ⟨5+2*q.length+1,out⟩ 1 B := by
    apply registerWrite_path finish (i:=0) (m:=v) (x:=(if trace then 6 else 3)) (y:=0)
      (z:=(if trace then 6 else 3))
    · rfl
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final written
    · cases trace <;> norm_num <;> omega
  refine ⟨out,?_,by cases trace <;> rfl,?_⟩
  · have path := boundedPath_trans first (boundedPath_trans written last)
    have pc : restoreAddress trace-1=5+2*q.length+1 := by unfold restoreAddress q;omega
    rw [pc]
    exact boundedPath_mono path (by omega)
  · apply output_zero_suffix trace a out (by simp [out])
    · intro i hi off
      rw [show out i=v i by simp only [out,Function.update_of_ne off],old i hi off]
      exact (Function.update_of_ne off _ _).trans (frame _ off)
    · intro i hi
      rw [show out (al+3+i)=v (al+3+i) by
        simp only [out,Function.update_of_ne (by omega : al+3+i≠0)]]
      exact words i hi

def PositiveExtendedCertificate (trace : Bool) (body : Program) (K C : ℕ) : Prop :=
  ∀ a b : ℕ, 0<b → b≤a →
    let I := EuclidInput a b
    let ini : State := ⟨0,inputMemory I⟩
    ∃ fuel final, fuel≤K*bitLength a*bitLength b ∧
      run body ini fuel=some final ∧ body.getD final.pc .halt=.halt ∧
      outputMatches final.memory (extendedEuclidOutput trace a b) ∧
      CellLimit body ini fuel (C*((serialize I).length+1)^2)

theorem universal_guarded_extended (trace : Bool) (body : Program) (K C : ℕ) (Cpos : 0<C)
    (positive : PositiveExtendedCertificate trace body K C) :
    ∀ a b : ℕ, b≤a →
      ComputesWithin (guardedExtendedEuclid trace body) (EuclidInput a b)
        (extendedEuclidOutput trace a b) (((K+38:ℕ):ℝ)*(bitLength a:ℝ)*(bitLength b:ℝ)) C 2 := by
  intro a b order
  let P := guardedExtendedEuclid trace body
  let I := EuclidInput a b
  let ini : State := ⟨0,inputMemory I⟩
  let n := (serialize I).length
  let B := C*(n+1)^2
  let X := bitLength (a:ℤ)
  let Y := bitLength (b:ℤ)
  have lens : 1≤X ∧ 1≤Y := ⟨Nat.le_max_left _ _,Nat.le_max_left _ _⟩
  have prod : 1≤X*Y := by simpa using Nat.mul_le_mul lens.1 lens.2
  have square : n+1 ≤ (n+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have size : n+1≤B := square.trans (Nat.le_mul_of_pos_left _ Cpos)
  have capToTime (e : ℕ) : B≤C*(n+e+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨g,initial,gClock,reach,gCap,kind⟩ := extendedGuard_dispatch trace body a b
  have cap := cellLimit_le gCap size
  have timeSum : K*X*Y+38≤(K+38)*X*Y := by
    have h : 38≤38*(X*Y) := by simpa using Nat.mul_le_mul_left 38 prod
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 38]
    exact Nat.add_le_add_left h _
  by_cases zero : b=0
  · subst b
    simp only [if_pos rfl] at reach kind
    have room : (binaryDigits a).length+20≤B := by
      have l : n=(binaryDigits a).length+6 := by
        dsimp [n,I]; rw [euclidInput_len]; rfl
      have pos : 7≤n+1 := by omega
      have enough : (n+1)*3≤(n+1)^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (by omega)
      exact (show (binaryDigits a).length+20≤(n+1)*3 by
        have h : 1≤(binaryDigits a).length := by
          rw [binaryDigits_width]
          exact Nat.le_max_left _ _
        omega).trans (enough.trans (Nat.le_mul_of_pos_left _ Cpos))
    obtain ⟨out,path,halt,answer⟩ := complete_zero_branch trace body a B initial kind.2
      (cap g le_rfl _ reach) room
    obtain ⟨f,fClock,finish,tail⟩ := path
    let final : State := ⟨restoreAddress trace-1,out⟩
    have endrun : run P ini (g+f) = some final := by rw [euclid_run_add,reach]; exact finish
    have cost : g+f+1≤(K+38)*X*Y := by omega
    have limit := cellLimit_append reach cap tail
    refine ⟨g+f+1,by exact_mod_cast cost,g+f,final,rfl,endrun,halt,answer,?_⟩
    intro e he state hs k
    exact (limit _ he state hs k).trans (capToTime _)
  · rw [if_neg zero] at reach kind
    obtain ⟨f,last,fClock,go,halt,answer,pathCap⟩ := positive a b (Nat.pos_of_ne_zero zero) order
    let offset := restoreAddress trace+1
    have atBody : run P ini g=some (euclidPlace offset ini) := by rw [reach,kind]; rfl
    have follow : run P (euclidPlace offset ini) f = some (euclidPlace offset last) := by
      rw [extendedGuard_run_placed,go]; rfl
    have execution : run P ini (g+f)=some (euclidPlace offset last) := by
      rw [euclid_run_add,atBody]; exact follow
    have endHalt : P.getD (euclidPlace offset last).pc .halt=.halt := by
      change P.getD (restoreAddress trace+1+last.pc) .halt=.halt
      rw [extendedGuard_fetch,halt]
      rfl
    have localCap : CellLimit P (euclidPlace offset ini) f B := by
      intro elapsed he state hs i
      rw [extendedGuard_run_placed] at hs
      cases old : run body ini elapsed with
      | none => simp [old] at hs
      | some prior =>
        have equal : euclidPlace offset prior = state := Option.some.inj (by simpa only [old,Option.map_some] using hs)
        rw [←equal]
        exact pathCap elapsed he prior old i
    have limit := cellLimit_append atBody cap localCap
    have cost : g+f+1≤(K+38)*X*Y := by change f≤K*X*Y at fClock; omega
    refine ⟨g+f+1,by exact_mod_cast cost,g+f,euclidPlace offset last,rfl,execution,endHalt,answer,?_⟩
    intro e he state hs k
    exact (limit e he state hs k).trans (capToTime e)

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid

open ANTLocal ANTLocal.IntRAM AdaptiveDivision SignedTrace

private theorem rowCells_le_traceCells (r : Euclid.Row) (rs : List Euclid.Row)
    (mem : r ∈ rs) : (rowCells r).length ≤ (traceCells rs).length := by
  induction rs with
  | nil => simp at mem
  | cons head tail ih =>
    rw [traceCells_cons,List.length_append]
    obtain rfl|inside := List.mem_cons.mp mem
    · omega
    · have bound := ih inside
      omega

theorem result_mem_sourceTrace (a b : ℕ) : Euclid.result a b ∈ Euclid.trace a b := by
  rw [←forwardResult_initial,←forwardTrace_initial a b,forwardResult_penultimate]
  have length := forwardTrace_length a b PairedCoefficients.initial
  rw [List.getD_eq_getElem _ _ (show (forwardTrace a b PairedCoefficients.initial).length-2 <
      (forwardTrace a b PairedCoefficients.initial).length by omega)]
  exact List.getElem_mem _

theorem extendedOutput_length_le (trace : Bool) (a b : ℕ) (order : b ≤ a) :
    (serialize (extendedEuclidOutput trace a b)).length ≤
      46*bitLength (a:ℤ)*bitLength (b:ℤ) := by
  have full := extended_euclid_trace_serialized_length_le a b order
  cases trace
  · change (serialize (rowEntries (Euclid.result a b))).length ≤ _
    rw [serializeTriples_eq] at full
    have shorter := rowCells_le_traceCells (Euclid.result a b) (Euclid.trace a b)
      (result_mem_sourceTrace a b)
    change (rowCells (Euclid.result a b)).length+1 ≤ _
    simp only [List.length_cons] at full
    omega
  · exact full

theorem extendedStorage_spaced (a : ℕ) : 259+15*(a.size+2) ≤ traceStorage a := by
  let w := a.size+2
  have wn : 1 ≤ w := by dsimp [w];omega
  have w2 : w ≤ w^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left w wn
  change 259+15*w ≤ 259+1000*w^2
  omega

theorem extendedStorage_room (trace : Bool) (a b : ℕ) (order : b ≤ a) :
    traceStorage a + ((extendedEuclidOutput trace a b).flatMap serializeInteger).length+1 ≤
      serializedEnvelope a b := by
  let N := (serialize (EuclidInput a b)).length+1
  let W := a.size+2
  let X := bitLength (a:ℤ)
  let D := bitLength (b:ℤ)
  have size : a.size≤X := by
    dsimp [X,bitLength]
    exact Nat.le_max_right _ _
  have widths : N=X+D+6 := by
    dsimp [N,X,D]
    rw [input_width_accounting] <;> omega
  have squareW : W^2 ≤ N^2 := by
    rw [pow_two,pow_two]
    have le : W ≤ N := by dsimp [W];omega
    exact Nat.mul_le_mul le le
  have squareProduct : X*D ≤ N^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have squarePositive : 1 ≤ N^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (show 1≤N by omega) (show 1≤N by omega)
  have encoded := extendedOutput_length_le trace a b order
  have bound : ((extendedEuclidOutput trace a b).flatMap serializeInteger).length+1 ≤ 46*(X*D) := by
    simpa only [serialize,List.length_cons,Nat.mul_assoc] using encoded
  change 259+1000*W^2+((extendedEuclidOutput trace a b).flatMap serializeInteger).length+1 ≤ 1048576*N^2
  omega

theorem extendedOutput_canonicalHead (trace : Bool) (a b : ℕ) :
    ∃ (width : ℕ) (tail : List ℤ), (extendedEuclidOutput trace a b).flatMap serializeInteger = 0::(width:ℤ)::tail := by
  have existsHead : ∃ (r : ℕ) (rest : List ℤ), extendedEuclidOutput trace a b = (r:ℤ)::rest := by
    cases trace
    · exact ⟨(Euclid.result a b).r,[(Euclid.result a b).s,(Euclid.result a b).t],rfl⟩
    · change ∃ (r : ℕ) (rest : List ℤ), (Euclid.trace a b).flatMap rowEntries=(r:ℤ)::rest
      rw [←forwardTrace_initial]
      by_cases zero : b=0
      · subst b
        rw [forwardTrace,dif_pos rfl]
        exact ⟨a,_,rfl⟩
      · rw [forwardTrace,dif_neg zero]
        exact ⟨a,_,rfl⟩
  obtain ⟨r,rest,eq⟩ := existsHead
  rw [eq]
  exact ⟨bitLength (r:ℤ),_,canonicalHead r rest⟩

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid

open ANTLocal ANTLocal.IntRAM AdaptiveDivision

/-- The positive-divisor path accounts for startup, the initial row, initial
division and direct quotient copy, the remaining rounds, and output draining. -/
def extendedBodyClock (a b tailLength : ℕ) : ℕ :=
  let W := a.size+2
  let w := b.size+1
  let k := a.size-b.size+1
  relocationTicks a b+42+90*W+(35+13*w+k*(28+32*w))+
    (euclidMachineClock b (a%b)+coefficientReplayClock W 80 200 (180*W) b (a%b))+
    (14+5*tailLength)

theorem extendedOutput_tail_length_le (trace : Bool) (a b width : ℕ) (tail : List ℤ)
    (order : b≤a) (layout : (extendedEuclidOutput trace a b).flatMap serializeInteger=0::(width:ℤ)::tail) :
    tail.length ≤ 46*bitLength (a:ℤ)*bitLength (b:ℤ) := by
  have h := extendedOutput_length_le trace a b order
  rw [serialize,layout] at h
  simp only [List.length_cons] at h
  omega

set_option maxHeartbeats 1300000 in
theorem extendedBodyClock_product_le (a b n : ℕ) (positive : 0<b) (order : b≤a)
    (output : n ≤ 46*bitLength (a:ℤ)*bitLength (b:ℤ)) :
    extendedBodyClock a b n ≤ 5000*bitLength (a:ℤ)*bitLength (b:ℤ) := by
  let X := bitLength (a:ℤ)
  let D := bitLength (b:ℤ)
  let W := a.size+2
  let w := b.size+1
  let k := a.size-b.size+1
  let M := X*D
  have oneX : 1≤X := Nat.le_max_left _ _
  have oneD : 1≤D := Nat.le_max_left _ _
  have oneM : 1≤M := by simpa [M] using Nat.mul_le_mul oneX oneD
  have xM : X≤M := by simpa only [M,Nat.mul_one] using Nat.mul_le_mul_left X oneD
  have dM : D≤M := by simpa only [M,Nat.one_mul] using Nat.mul_le_mul_right D oneX
  have aSize : a.size≤X := Nat.le_max_right _ _
  have bSize : b.size≤D := Nat.le_max_right _ _
  have wBound : W≤3*X := by dsimp [W];omega
  have kBound : k≤X := by
    have bPos := Nat.size_pos.mpr positive
    dsimp [k]
    omega
  have relocation : relocationTicks a b ≤ 30*M := by
    unfold relocationTicks
    rw [input_width_accounting]
    change 4+(5*(X+D+5-2)+1) ≤ _
    omega
  have arith : euclidMachineClock a b ≤ 793*M := by
    have h := euclidMachineClock_le a b order
    have h' : euclidMachineClock a b ≤ 1+792*M := by
      simpa only [M,Nat.mul_assoc] using h
    omega
  have roundExact : actualRoundClock a b + euclidMachineClock b (a%b)=euclidMachineClock a b := by
    conv_rhs => rw [euclidMachineClock,dif_neg positive.ne']
  have firstExact : 35+13*w+k*(28+32*w)=actualRoundClock a b+13+8*k := by
    unfold actualRoundClock
    change 35+13*w+k*(28+32*w)=22+13*w+k*(20+32*w)+13+8*k
    ring
  have cols : quotientColumnCount b (a%b)≤4*D := by
    have h := remainingQuotientColumns_le a b
    simp only [remainingQuotientColumns,if_neg positive.ne'] at h
    change quotientColumnCount b (a%b)≤3*D+1 at h
    omega
  have ds : Euclid.divisions b (a%b)≤3*D := by
    have lesser := Nat.mod_lt a positive
    have trace := euclid_trace_length_le b (a%b) lesser.le
    have modSize := Nat.size_le_size lesser.le
    unfold Euclid.divisions
    omega
  have prodCols : W*quotientColumnCount b (a%b)≤12*M := by
    calc
      _ ≤ (3*X)*(4*D) := Nat.mul_le_mul wBound cols
      _ = _ := by dsimp [M];ring
  have prodRows : W*Euclid.divisions b (a%b)≤9*M := by
    calc
      _ ≤ (3*X)*(3*D) := Nat.mul_le_mul wBound ds
      _ = _ := by dsimp [M];ring
  have bitCharge : 80*W*quotientColumnCount b (a%b)≤960*M := by
    have h := Nat.mul_le_mul_left 80 prodCols
    simpa only [←Nat.mul_assoc,Nat.reduceMul] using h
  have rowCharge : 200*W*Euclid.divisions b (a%b)≤1800*M := by
    have h := Nat.mul_le_mul_left 200 prodRows
    simpa only [←Nat.mul_assoc,Nat.reduceMul] using h
  have replay : coefficientReplayClock W 80 200 (180*W) b (a%b)≤3300*M := by
    rw [coefficientReplayClock_exact]
    omega
  have drain : 14+5*n≤244*M := by
    change n≤46*X*D at output
    rw [Nat.mul_assoc] at output
    change n≤46*M at output
    omega
  change relocationTicks a b+42+90*W+(35+13*w+k*(28+32*w))+
    (euclidMachineClock b (a%b)+coefficientReplayClock W 80 200 (180*W) b (a%b))+
      (14+5*n) ≤ 5000*X*D
  rw [Nat.mul_assoc,firstExact]
  change _ ≤ 5000*M
  omega

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open ANTLocal.RandomIntRAM (deterministicCode)
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety
open InverseMachine ExtendedMachine

def remainderAllocated (W : ℕ) : WordTriple := ⟨259,259+W,259+2*W⟩

structure ExtendedBootLocations (P : Program) : Prop where
  relocate : ∀ i < 9, P.getD i .halt = (deterministicCode ((setup false).emit 0)).getD i .halt
  banks : Occurs P 9 bankBootBlock
  metadata : Occurs P 21 inverseSetupBlock
  second : Occurs P 36 expandedBootBlock
  stage : Occurs P 44 traceInitBlock

set_option maxHeartbeats 1600000 in
theorem positiveExtended_boot (P : Program) (a b : ℕ) (pos : 0 < b) (order : b ≤ a)
    (loc : ExtendedBootLocations P) (bankRoom : 259+15*(a.size+2) ≤ serializedEnvelope a b)
    (stageRoom : traceStorage a ≤ serializedEnvelope a b) :
    let W := a.size+2
    let B := serializedEnvelope a b
    ∃ out, BoundedPath P ⟨0,inputMemory (EuclidInput a b)⟩ ⟨51,out⟩
        (relocationTicks a b+42) B ∧
      CoreState out a b W B (remainderAllocated W) (tAllocated W) (sAllocated W)
        PairedCoefficients.initial ∧ TraceBuffer out (traceStorage a) a.size [] ∧
      (∀ i < W, out (259+9*W+i)=0) := by
  let W := a.size+2
  let B := serializedEnvelope a b
  have wp : 0 < W := by dsimp [W]; omega
  obtain ⟨entry,reloc,oldBanks,oldReady,oldBits,oldZero⟩ :=
    positiveBoot_bounded_framed P a b pos order loc.relocate loc.banks
  have rebase : 259+(a.size+2)+(a.size+2)=259+2*W := by dsimp [W]; omega
  rw [rebase] at oldBanks oldReady
  obtain ⟨u,metadataRun,_,wReg,_,tRegP,tRegC,tRegA,qReg,_,phase,smallMeta,largeMeta⟩ :=
    inverseSetup_run P 21 a B entry loc.metadata oldReady.numWidth (boundedPath_final reloc) bankRoom
  obtain ⟨v,second,sRegP,sRegC,sRegA,sOn,tOn,bootFrame⟩ :=
    expandedBoot_run P 36 W B u loc.second wReg tRegC wp bankRoom (boundedPath_final metadataRun)
  have nd : v numeratorWidth=(a.size:ℤ) := by
    rw [bootFrame _ (by decide) (by decide) (by decide) (by change 40 ≠ 259+5*W; omega)
      (by change 40 ≠ 259+10*W; omega),smallMeta _ (by decide) (by decide)]
    exact oldReady.numWidth
  obtain ⟨out,staged,count,base,cursor,storedWidth,stageFrame⟩ :=
    traceInit_run P 44 a B v loc.stage nd (boundedPath_final second) stageRoom
  have unaffected (i : ℕ) (stage : i < 64 ∨ 68 ≤ i)
      (r0 : i ≠ sPrevious) (r1 : i ≠ sCurrent) (r2 : i ≠ sNext)
      (s0 : i ≠ 259+5*W) (s1 : i ≠ 259+10*W) : out i=u i :=
    (stageFrame i stage).trans (bootFrame i r0 r1 r2 s0 s1)
  have highKeep (i : ℕ) (lo : 259 ≤ i) (offS : i ≠ 259+5*W) (offT : i ≠ 259+10*W) :
      out i=entry i :=
    (unaffected i (.inr (by omega)) (by change i ≠ 96; omega) (by change i ≠ 97; omega)
      (by change i ≠ 98; omega) offS offT).trans (largeMeta i lo)
  have zero (i : ℕ) (large : 259+3*W ≤ i) (offS : i ≠ 259+5*W) (offT : i ≠ 259+10*W) :
      out i=0 := (highKeep _ (by omega) offS offT).trans (oldZero _ large)
  have win : BankWindow (259+2*W) (259+W) 259 W := by constructor <;> omega
  have live : RoundReady out (259+2*W) (259+W) 259 a b := by
    apply liveRemainder_frame oldReady win order le_rfl
    · intro i which
      have loHi : 32 ≤ i ∧ i < 64 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at which
        rcases which with rfl|rfl|rfl|rfl|rfl <;> decide
      exact (unaffected i (.inl loHi.2) (by change i ≠ 96; omega) (by change i ≠ 97; omega)
        (by change i ≠ 98; omega) (by omega) (by omega)).trans (smallMeta i loHi.1 loHi.2)
    · intro i lo hi
      exact highKeep i lo (by omega) (by omega)
  have ordinary (i : ℕ) (p : i=69 ∨ i=92 ∨ i=93 ∨ i=70 ∨ i=82 ∨ i=73) : out i=u i := by
    have lo : 68 ≤ i := by rcases p with h|h|h|h|h|h <;> omega
    have hi : i < 96 := by rcases p with h|h|h|h|h|h <;> omega
    exact unaffected i (.inr lo) (by change i ≠ 96; omega) (by change i ≠ 97; omega)
      (by change i ≠ 98; omega) (by omega) (by omega)
  have sPv : ∀ i < W, out (259+5*W+i)=if i=0 then 1 else 0 := by
    intro i hi
    by_cases eq : i=0
    · subst i
      simpa using (stageFrame _ (.inr (by omega))).trans sOn
    · exact (zero _ (by omega) (by omega) (by omega)).trans (if_neg eq).symm
  have sCu : ∀ i < W, out (259+6*W+i)=0 := by
    intro i hi
    exact zero _ (by omega) (by omega) (by omega)
  have sAc : ∀ i < W, out (259+7*W+i)=0 := by
    intro i hi
    exact zero _ (by omega) (by omega) (by omega)
  have tPv : ∀ i < W, out (259+9*W+i)=0 := by
    intro i hi
    exact zero _ (by omega) (by omega) (by omega)
  have tCu : ∀ i < W, out (259+10*W+i)=if i=0 then 1 else 0 := by
    intro i hi
    by_cases eq : i=0
    · subst i
      simpa using (stageFrame _ (.inr (by omega))).trans tOn
    · exact (zero _ (by omega) (by omega) (by omega)).trans (if_neg eq).symm
  have tAc : ∀ i < W, out (259+11*W+i)=0 := by
    intro i hi
    exact zero _ (by omega) (by omega) (by omega)
  have unitBits {p : ℕ} (h : ∀ i < W, out (p+i)=if i=0 then 1 else 0) (i : ℕ) (hi : i < W) :
      out (p+i)=0 ∨ out (p+i)=1 := by
    rw [h _ hi]
    by_cases eq : i=0 <;> simp [eq]
  have tst : CoefficientState out (259+9*W) (259+10*W) (259+11*W) W 0 1 true :=
    ⟨(ordinary _ (by simp [coeffPrevious])).trans tRegP,
      (ordinary _ (by simp [coeffCurrent])).trans tRegC,
      (ordinary _ (by simp [coeffNext])).trans tRegA,(ordinary _ (by simp [coeffWidth])).trans wReg,
      (ordinary _ (by simp [coeffSign])).trans phase,fun i hi => .inl (tPv i hi),
      positiveWord_zero tPv,unitBits tCu,positiveWord_unit (by omega) tCu,tAc⟩
  have sst : SecondCoefficientState out (259+5*W) (259+6*W) (259+7*W) W 1 0 true :=
    ⟨(stageFrame _ (.inr (by decide))).trans sRegP,(stageFrame _ (.inr (by decide))).trans sRegC,
     (stageFrame _ (.inr (by decide))).trans sRegA,(ordinary _ (by simp [coeffWidth])).trans wReg,
     (ordinary _ (by simp [coeffSign])).trans phase,unitBits sPv,positiveWord_unit (by omega) sPv,
     fun i hi => .inl (sCu i hi),positiveWord_zero sCu,sAc⟩
  have heap : BinaryHeap (259+15*W) out := by
    intro i lo hi
    by_cases hitS : i=259+5*W
    · subst i
      rw [stageFrame _ (.inr (by omega)),sOn]
      decide
    · by_cases hitT : i=259+10*W
      · subst i
        rw [stageFrame _ (.inr (by omega)),tOn]
        decide
      · rw [highKeep _ lo hitS hitT]
        exact oldBits _ lo
  have q : out quotientBaseReg = ((259+12*W:ℕ):ℤ) :=
    (ordinary _ (by simp [quotientBaseReg])).trans qReg
  have all := boundedPath_trans reloc (boundedPath_trans metadataRun (boundedPath_trans second staged))
  have clock : (relocationTicks a b+12)+(15+(8+7))=relocationTicks a b+42 := by omega
  refine ⟨out,clock ▸ all,⟨live,oldBanks,win,tst,sst,tAllocated_layout W,sAllocated_layout W,
    q,heap,boundedPath_final all⟩,?_,tPv⟩
  exact ⟨by simpa using count,by simpa using cursor,base,storedWidth,by simp⟩

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety InverseMachine

theorem countQuotient_run (P : Program) (pc x d B : ℕ) (m : Memory)
    (loc : Occurs P pc quotientCountBlock) (xw : m numeratorWidth=(x.size:ℤ)) (dw : m divisorWidth=(d.size:ℤ))
    (order : d ≤ x) (cap : x.size+1 ≤ B) (safe : StoreBound B m) :
    let t := x.size-d.size+1
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+2,out⟩ 2 B ∧ out quotientCountReg=(t:ℤ) ∧
      ∀ i, i ≠ quotientCountReg → out i=m i := by
  let t := x.size-d.size+1
  let u := Function.update m quotientCountReg ((x.size-d.size:ℕ):ℤ)
  let out := Function.update u quotientCountReg (t:ℤ)
  have width := Nat.size_le_size order
  have h0 : P.getD (pc+0) .halt =
    .arithmetic .sub (reg numeratorWidth) (reg divisorWidth) (.direct quotientCountReg) :=
    loc ⟨0,by decide⟩
  have f0 : P.getD pc .halt =
      .arithmetic .sub (reg numeratorWidth) (reg divisorWidth) (.direct quotientCountReg) := by
    simpa only [Nat.add_zero] using h0
  have f1 : P.getD (pc+1) .halt =
    .arithmetic .add (reg quotientCountReg) (imm 1) (.direct quotientCountReg) :=
    loc ⟨1,by decide⟩
  have one : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B := by
    apply registerWrite_path f0 (m:=m) (x:=x.size) (y:=d.size)
      (z:=((x.size-d.size:ℕ):ℤ)) (i:=quotientCountReg)
    · exact congrArg some xw
    · exact congrArg some dw
    · simp [arithmetic,Int.natCast_sub width]
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using (show x.size-d.size≤B by omega)
  have two : BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,out⟩ 1 B := by
    apply registerWrite_path f1 (m:=u) (x:=(x.size-d.size:ℕ)) (y:=1)
      (z:=(t:ℤ)) (i:=quotientCountReg)
    · simp [ANTLocal.IntRAM.read,u]
    · rfl
    · rw [show (t:ℤ)=((x.size-d.size:ℕ):ℤ)+1 by simp [t]]
      rfl
    · rfl
    · exact boundedPath_final one
    · simpa only [Int.natAbs_natCast] using (show t≤B from by dsimp [t]; omega)
  exact ⟨out,boundedPath_trans one two,by simp only [out,Function.update_self,t],fun i hi => by
    simp only [out,u,Function.update_of_ne hi]⟩


end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open ANTLocal.RandomIntRAM (deterministicCode)
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety InverseMachine ExtendedMachine

def extendedDivide : Block := seq quotientCountBlock recordingBlock

theorem extendedDivide_places {P : Program} {pc : ℕ} (loc : Occurs P pc extendedDivide) :
    Occurs P pc quotientCountBlock ∧ Occurs P (pc+2) recordingBlock := by
  exact ⟨by simpa only [Nat.add_zero] using (assembly_slice P pc 0 extendedDivide
    quotientCountBlock loc rfl rfl (by decide) rfl),
    assembly_slice P pc 2 extendedDivide recordingBlock loc rfl rfl (by decide) rfl⟩

/-- The staged logical output can survive other RAM phases while its
workspace controls and all its serialized cells stay the same. -/
theorem bufferPreserved {m z : Memory} {base header : ℕ} {xs : List ℤ}
    (old : TraceBuffer m base header xs)
    (ctrl : ∀ i, 64 ≤ i → i < 68 → z i=m i)
    (data : ∀ i, base ≤ i → z i=m i) : TraceBuffer z base header xs :=
  ⟨(ctrl _ (by decide) (by decide)).trans old.count,
    (ctrl _ (by decide) (by decide)).trans old.cursor,
    (ctrl _ (by decide) (by decide)).trans old.start,
    (ctrl _ (by decide) (by decide)).trans old.firstWidth,
    fun j hj => (data _ (by omega)).trans (old.data j hj)⟩

def divisionKeep (r : WordTriple) (W t i : ℕ) : Prop :=
  64 ≤ i ∧ i ≠ quotientWritePtr ∧ i ≠ quotientCountReg ∧
    (i < r.scratch ∨ r.scratch+W ≤ i) ∧ (i < 259+12*W ∨ 259+12*W+t ≤ i)

set_option maxHeartbeats 1500000 in
theorem extendedDivide_run (P : Program) (pc x d W B : ℕ) (m : Memory)
    (r t s : WordTriple) (c : PairedCoefficients)
    (loc : Occurs P pc extendedDivide) (before : CoreState m x d W B r t s c)
    (pos : 0 < d) (order : d ≤ x) (width : x.size+2 ≤ W) (room : 259+15*W ≤ B) :
    let q := 259+12*W
    let k := x.size-d.size+1
    let w := d.size+1
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+86,out⟩ (23+13*w+k*(23+32*w)) B ∧
      CoreState out d (x%d) W B r.rotate t s c ∧ out coeffCount=(k:ℤ) ∧
      (∀ i < k, out (q+i)=QuotientDigit x d i) ∧
      (∀ i, divisionKeep r W k i → out i=m i) := by
  let q := 259+12*W
  let k := x.size-d.size+1
  let w := d.size+1
  obtain ⟨countAt,recordAt⟩ := extendedDivide_places loc
  obtain ⟨u,entries,qCount,noCount⟩ := countQuotient_run P pc x d B m countAt
    before.ready.numWidth before.ready.divWidth order (by omega) before.safe
  have uLive : CoreState u x d W B r t s c := by
    apply before.transported order width ?_ ?_ (boundedPath_final entries)
    · intro i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact noCount _ (by decide)
    · intro i lo hi
      exact noCount _ (by change i ≠ 74; omega)
  obtain ⟨out,recRun,ready,banks,win,bin,safe,qptr,_,qb,frame⟩ :=
    recording_round P (pc+2) r.scratch r.current r.previous W B x d u recordAt
      uLive.banks uLive.window uLive.ready pos order width uLive.quotient room uLive.binary uLive.safe
  have roomAt := before.window.aHi
  have roomLow := before.window.aLo
  have controlled (i : ℕ) (lo : 64 ≤ i) (hi : i < 259) (skip : i ≠ 74) (skip' : i ≠ 76) :
      out i=m i := (frame i lo skip' (.inl (by omega)) (.inl (by omega))).trans (noCount i skip)
  have unchangedWords (i : ℕ) (lo : 259+5*W ≤ i) (high : i < q) : out i=m i :=
    (frame i (by omega) (by change i ≠ 76; omega) (.inr (by omega)) (.inl high)).trans
      (noCount _ (by change i ≠ 74; omega))
  have boundsT := before.tBanks
  have boundsS := before.sBanks
  have tkeep : CoefficientState out t.previous t.current t.scratch W c.tPrev c.tCurr c.negative := by
    apply before.tState.transport
    · intro i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> exact controlled _ (by decide) (by decide) (by decide) (by decide)
    · intro i hi
      have a := boundsT.prevLo; have b := boundsT.prevHi
      exact unchangedWords _ (by omega) (by dsimp [q]; omega)
    · intro i hi
      have a := boundsT.curLo; have b := boundsT.curHi
      exact unchangedWords _ (by omega) (by dsimp [q]; omega)
    · intro i hi
      have a := boundsT.nextLo; have b := boundsT.nextHi
      exact unchangedWords _ (by omega) (by dsimp [q]; omega)
  have skeep : SecondCoefficientState out s.previous s.current s.scratch W c.sPrev c.sCurr c.negative := by
    apply before.sState.transport
    · intro i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> exact controlled _ (by decide) (by decide) (by decide) (by decide)
    · intro i hi
      have a := boundsS.prevLo; have b := boundsS.prevHi
      exact unchangedWords _ (by omega) (by dsimp [q]; omega)
    · intro i hi
      have a := boundsS.curLo; have b := boundsS.curHi
      exact unchangedWords _ (by omega) (by dsimp [q]; omega)
    · intro i hi
      have a := boundsS.nextLo; have b := boundsS.nextHi
      exact unchangedWords _ (by omega) (by dsimp [q]; omega)
  have outCount : out coeffCount=(k:ℤ) :=
    (frame 74 (by decide) (by decide) (.inl (by omega)) (.inl (by omega))).trans qCount
  have finish : CoreState out d (x%d) W B r.rotate t s c :=
    ⟨ready,banks,win,tkeep,skeep,boundsT,boundsS,qptr,bin,safe⟩
  have done := boundedPath_trans entries recRun
  have clocks : 2+(21+13*w+k*(23+32*w))=23+13*w+k*(23+32*w) := by ring
  refine ⟨out,?_,finish,outCount,qb,?_⟩
  · convert done using 1 <;> dsimp [w, k] at * <;> omega
  · intro i h
    exact (frame i h.1 h.2.1 h.2.2.2.1 h.2.2.2.2).trans (noCount _ h.2.2.1)

theorem divisionKeepsBuffer {m n : Memory} {r : WordTriple} {W k base header : ℕ}
    {xs : List ℤ} (win : BankWindow r.scratch r.current r.previous W)
    (digits : k ≤ W) (large : 259+15*W ≤ base) (old : TraceBuffer m base header xs)
    (frame : ∀ i, divisionKeep r W k i → n i=m i) :
    TraceBuffer n base header xs := by
  have lo := win.aLo
  have hi := win.aHi
  apply bufferPreserved old
  · intro i h₁ h₂
    apply frame
    exact ⟨h₁,by change i ≠ 76; omega,by change i ≠ 74; omega,.inl (by omega),.inl (by omega)⟩
  · intro i h
    apply frame
    have h : 259+15*W ≤ i := large.trans h
    exact ⟨by omega,by change i ≠ 76; omega,by change i ≠ 74; omega,.inr (by omega),.inr (by omega)⟩

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety InverseMachine ExtendedMachine

def WordTriple.swapInputs (t : WordTriple) : WordTriple := ⟨t.current,t.previous,t.scratch⟩

theorem MagnitudeBanks.swapInputs {W lo hi : ℕ} {t : WordTriple}
    (g : MagnitudeBanks W lo hi t) : MagnitudeBanks W lo hi t.swapInputs :=
  ⟨g.curLo,g.prevLo,g.nextLo,g.curHi,g.prevHi,g.nextHi,g.prevCur.symm,g.curNext,g.prevNext⟩

def firstDivision : Block := seq extendedDivide firstCoefficientRound

def laterDivision : Block := seq extendedDivide dualCoefficientRound

private theorem firstDivision_places {P : Program} {pc : ℕ} (loc : Occurs P pc firstDivision) :
    Occurs P pc extendedDivide ∧ Occurs P (pc+86) firstCoefficientRound := by
  exact ⟨by simpa only [Nat.add_zero] using (assembly_slice P pc 0 firstDivision
    extendedDivide loc rfl rfl (by decide) rfl),
    assembly_slice P pc 86 firstDivision firstCoefficientRound loc rfl rfl (by decide) rfl⟩

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 18000 in
private theorem laterDivision_places {P : Program} {pc : ℕ} (loc : Occurs P pc laterDivision) :
    Occurs P pc extendedDivide ∧ Occurs P (pc+86) dualCoefficientRound := by
  exact ⟨by simpa only [Nat.add_zero] using (assembly_slice P pc 0 laterDivision
    extendedDivide loc rfl rfl (by decide) rfl),
    assembly_slice P pc 86 laterDivision dualCoefficientRound loc rfl rfl (by decide) rfl⟩

private theorem coefficientFrameEarly (i : ℕ) (lo : 32 ≤ i) (hi : i ≤ 68) : retainedCoefficientCell i := by
  change 32 ≤ i ∧ i ≠ 69 ∧ i ≠ 92 ∧ i ≠ 93 ∧ i ≠ 70 ∧ i ≠ 75 ∧ i ≠ 94 ∧
    i ≠ 95 ∧ i ≠ 96 ∧ i ≠ 97 ∧ i ≠ 98 ∧ i ≠ 99
  exact ⟨lo,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem remainderAfterArithmetic {m out : Memory} {r : WordTriple}
    {x d W : ℕ} (ready : RoundReady m r.scratch r.current r.previous x d)
    (window : BankWindow r.scratch r.current r.previous W) (order : d ≤ x) (width : x.size+2 ≤ W)
    (same : ∀ i, retainedCoefficientCell i → i < 259+5*W → out i=m i) :
    RoundReady out r.scratch r.current r.previous x d := by
  apply liveRemainder_frame ready window order width
  · intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      exact same _ (by unfold retainedCoefficientCell; repeat constructor <;> decide) (by
        dsimp [scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth] <;> omega)
  · intro i lo hi
    exact same _ (retainedCoefficientCell_heap lo) (by omega)

private theorem bufferAfterArithmetic {m out : Memory} {W base head : ℕ} {xs : List ℤ}
    (large : 259+15*W ≤ base) (old : TraceBuffer m base head xs)
    (frame : ∀ i, retainedCoefficientCell i → (i < 259+5*W ∨ 259+12*W ≤ i) → out i=m i) :
    TraceBuffer out base head xs := by
  apply bufferPreserved old
  · intro i lo hi
    exact frame _ (coefficientFrameEarly _ (by omega) (by omega)) (.inl (by omega))
  · intro i hi
    exact frame _ (retainedCoefficientCell_heap (by omega)) (.inr (by omega))

set_option maxHeartbeats 1400000 in
theorem firstDivision_run (P : Program) (pc x d W B base head : ℕ) (m : Memory)
    (r t s : WordTriple) (rows : List ℤ) (loc : Occurs P pc firstDivision)
    (old : CoreState m x d W B r t s PairedCoefficients.initial)
    (zero : ∀ i < W, m (t.previous+i)=0)
    (buf : TraceBuffer m base head rows) (large : 259+15*W ≤ base)
    (pos : 0 < d) (order : d ≤ x) (width : x.size+2 ≤ W) (room : 259+15*W ≤ B) :
    let k := x.size-d.size+1
    let w := d.size+1
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+102,out⟩ (35+13*w+k*(28+32*w)) B ∧
      CoreState out d (x%d) W B r.rotate t.rotate s.swapInputs (PairedCoefficients.afterFirst (x/d)) ∧
      TraceBuffer out base head rows := by
  let k := x.size-d.size+1
  let w := d.size+1
  have widthD := Nat.size_le_size order
  have kW : k ≤ W := by dsimp [k]; omega
  obtain ⟨dAt,cAt⟩ := firstDivision_places loc
  obtain ⟨mid,divided,live,count,bits,frame⟩ :=
    extendedDivide_run P pc x d W B m r t s PairedCoefficients.initial dAt old pos order width room
  have tupper := live.tBanks.prevHi
  have tlower := live.tBanks.prevLo
  have alower := live.tBanks.nextLo
  have aupper := live.tBanks.nextHi
  have rem := old.window.aHi
  have prevZero (i : ℕ) (hi : i < W) : mid (t.previous+i)=0 := by
    rw [frame _ ⟨by omega,by change t.previous+i ≠ 76; omega,by change t.previous+i ≠ 74; omega,
      .inr (by omega),.inl (by omega)⟩]
    exact zero _ hi
  have midBuffer := divisionKeepsBuffer old.window kW large buf frame
  obtain ⟨out,advanced,oldT,newS,heap,after⟩ := firstCoefficientRound_run P (pc+86)
    (259+12*W) t.previous t.current t.scratch s.previous s.current s.scratch k W (x/d) (259+15*W) B
    mid true cAt (magnitudeBanks_firstGeometry live.tBanks live.sBanks kW (by omega))
    live.tState prevZero live.sState live.quotient count bits (first_quotient_fits x d pos order)
    live.binary live.safe
  have keep (i : ℕ) (kept : retainedCoefficientCell i)
      (apart : i < 259+5*W ∨ 259+12*W ≤ i) : out i=mid i := by
    apply after i kept
    rcases apart with h|h <;> omega
  have read : RoundReady out r.rotate.scratch r.rotate.current r.rotate.previous d (x%d) :=
    remainderAfterArithmetic live.ready live.window (Nat.mod_lt x pos).le (by omega)
      (fun i retain small => keep i retain (.inl small))
  have qptr : out quotientBaseReg=((259+12*W:ℕ):ℤ) :=
    (keep _ (by unfold retainedCoefficientCell; repeat constructor <;> decide) (.inl (by change 73 < 259+5*W; omega))).trans live.quotient
  have path := boundedPath_trans divided advanced
  have clocks : (23+13*w+k*(23+32*w))+(12+5*k)=35+13*w+k*(28+32*w) := by ring
  refine ⟨out,?_,⟨read,live.banks,live.window,oldT,newS,live.tBanks.rotate,live.sBanks.swapInputs,
    qptr,heap,boundedPath_final advanced⟩,bufferAfterArithmetic large midBuffer keep⟩
  convert path using 1 <;> dsimp [w, k] <;> ring

set_option maxHeartbeats 1800000 in
theorem laterDivision_run (P : Program) (pc A D x d W B base head : ℕ) (m : Memory)
    (r t s : WordTriple) (c : PairedCoefficients) (rows : List ℤ)
    (loc : Occurs P pc laterDivision) (old : CoreState m x d W B r t s c)
    (buf : TraceBuffer m base head rows) (large : 259+15*W ≤ base)
    (pos : 0 < d) (order : d ≤ x) (width : x.size+2 ≤ W) (room : 259+15*W ≤ B)
    (rootWidth : W=A.size+2) (inputOrder : D ≤ A) (det : PairDeterminants A D x d c) :
    let k := x.size-d.size+1
    let w := d.size+1
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+237,out⟩
        ((23+13*w+k*(23+32*w))+(51+40*W+k*(24+46*W))) B ∧
      CoreState out d (x%d) W B r.rotate t.rotate s.rotate (c.advance (x/d)) ∧
      TraceBuffer out base head rows := by
  let k := x.size-d.size+1
  let w := d.size+1
  have widthD := Nat.size_le_size order
  have kW : k ≤ W := by dsimp [k]; omega
  obtain ⟨dAt,cAt⟩ := laterDivision_places loc
  obtain ⟨mid,divided,live,count,bits,frame⟩ :=
    extendedDivide_run P pc x d W B m r t s c dAt old pos order width room
  have tP := live.tBanks.prevHi
  have tA := live.tBanks.nextHi
  have sP := live.sBanks.prevHi
  have sA := live.sBanks.nextHi
  have tP' := live.tBanks.prevLo
  have tA' := live.tBanks.nextLo
  have sP' := live.sBanks.prevLo
  have sA' := live.sBanks.nextLo
  have midBuffer := divisionKeepsBuffer old.window kW large buf frame
  have fits := advance_width_bounds A D x d c pos order inputOrder det
  change _ < 2^(A.size+2) ∧ _ < 2^(A.size+2) at fits
  rw [←rootWidth] at fits
  obtain ⟨out,advanced,newT,newS,heap,after⟩ := dualCoefficientRound_run P (pc+86)
    (259+12*W) t.previous t.current t.scratch s.previous s.current s.scratch k W (x/d)
    c.tPrev c.tCurr c.sPrev c.sCurr (259+15*W) B mid c.negative cAt
    (magnitudeBanks_dualGeometry live.tBanks live.sBanks (by omega))
    live.tState live.sState live.quotient count bits (first_quotient_fits x d pos order)
    fits.2 fits.1 live.binary live.safe
  have keep (i : ℕ) (kept : retainedCoefficientCell i)
      (apart : i < 259+5*W ∨ 259+12*W ≤ i) : out i=mid i := by
    apply after i kept <;> rcases apart with h|h <;> omega
  have read : RoundReady out r.rotate.scratch r.rotate.current r.rotate.previous d (x%d) :=
    remainderAfterArithmetic live.ready live.window (Nat.mod_lt x pos).le (by omega)
      (fun i retain small => keep i retain (.inl small))
  have qptr : out quotientBaseReg=((259+12*W:ℕ):ℤ) :=
    (keep _ (by unfold retainedCoefficientCell; repeat constructor <;> decide) (.inl (by change 73 < 259+5*W; omega))).trans live.quotient
  have path := boundedPath_trans divided advanced
  exact ⟨out,by simpa only [Nat.add_assoc] using path,
    ⟨read,live.banks,live.window,newT,newS,live.tBanks.rotate,live.sBanks.rotate,
     qptr,heap,boundedPath_final advanced⟩,bufferAfterArithmetic large midBuffer keep⟩

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open ANTLocal.RandomIntRAM (deterministicCode)
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety InverseMachine ExtendedMachine SignedTrace

def optionalRow (trace current : Bool) : Block :=
  if trace then signedRowBlock current else TwoSquaresMachine.Assembly.empty

def optionalRowLength (trace : Bool) : ℕ := if trace then 85 else 0

def optionalEntries (trace : Bool) (row : Euclid.Row) : List ℤ :=
  if trace then rowEntries row else []

def rowStream (trace : Bool) (x d : ℕ) (c : PairedCoefficients) : List ℤ :=
  if trace then (forwardTrace x d c).flatMap rowEntries
  else rowEntries (forwardResult x d c)

theorem rowStream_step (trace : Bool) (x d : ℕ) (c : PairedCoefficients) (pos : 0 < d) :
    rowStream trace x d c = optionalEntries trace (c.previousRow x) ++
      rowStream trace d (x%d) (c.advance (x/d)) := by
  cases trace with
  | false =>
    simp only [rowStream, optionalEntries, Bool.false_eq_true, if_false, List.nil_append]
    nth_rewrite 1 [forwardResult]
    rw [dif_neg pos.ne']
  | true =>
    simp only [rowStream, optionalEntries, if_pos rfl]
    nth_rewrite 1 [forwardTrace]
    rw [dif_neg pos.ne']
    rfl

theorem rowStream_zero (trace : Bool) (x : ℕ) (c : PairedCoefficients) :
    rowStream trace x 0 c = rowEntries (c.previousRow x) ++ optionalEntries trace (c.currentRow 0) := by
  cases trace with
  | false =>
    simp only [rowStream, optionalEntries, Bool.false_eq_true, if_false, List.append_nil]
    rw [forwardResult, dif_pos rfl]
  | true =>
    simp only [rowStream, optionalEntries, if_pos rfl]
    rw [forwardTrace, dif_pos rfl]
    rfl

theorem rowStream_initial (trace : Bool) (x d : ℕ) :
    rowStream trace x d PairedCoefficients.initial = extendedEuclidOutput trace x d := by
  cases trace
  · rw [rowStream,if_neg (by decide : ¬ false=true),forwardResult_initial]
    rfl
  · rw [rowStream,if_pos rfl,forwardTrace_initial]
    rfl

theorem rowRoom_prefix {base B : ℕ} {xs ys : List ℤ}
    (room : base+((xs++ys).flatMap serializeInteger).length ≤ B) :
    base+(xs.flatMap serializeInteger).length ≤ B := by
  simp only [List.flatMap_append,List.length_append] at room
  omega

theorem idleBounded {P : Program} {pc B : ℕ} {m : Memory} (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨pc,m⟩ 0 B := by
  refine ⟨0,le_rfl,rfl,?_⟩
  intro n hn state reaches
  have zero : n=0 := by omega
  subst n
  change some ⟨pc,m⟩=some state at reaches
  cases reaches
  exact safe

def cycleBody (trace : Bool) : Block :=
  seq (optionalRow trace false) laterDivision

def tailLoop (trace : Bool) : Block :=
  loopUntil .eq (reg divisorWidth) (imm 0) (cycleBody trace)

def tailExit (trace : Bool) : ℕ := optionalRowLength trace+239

def tailBlock (trace : Bool) : Block :=
  seq (tailLoop trace) (seq (signedRowBlock false) (optionalRow trace true))

structure TailPlacement (P : Program) (pc : ℕ) (trace : Bool) : Prop where
  test : P.getD pc .halt=.branch .eq (reg divisorWidth) (imm 0) (pc+tailExit trace)
  emitRow : Occurs P (pc+1) (optionalRow trace false)
  calculate : Occurs P (pc+(1+optionalRowLength trace)) laterDivision
  again : P.getD (pc+(optionalRowLength trace+238)) .halt=.branch .eq (imm 0) (imm 0) pc
  last : Occurs P (pc+tailExit trace) (signedRowBlock false)
  zero : Occurs P (pc+(tailExit trace+85)) (optionalRow trace true)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem tailPlaces {P : Program} {pc : ℕ} {trace : Bool}
    (loc : Occurs P pc (tailBlock trace)) : TailPlacement P pc trace := by
  have lenOpt (st : ℕ) (cur : Bool) :
      (deterministicCode ((optionalRow trace cur).emit st)).length=optionalRowLength trace := by
    cases trace <;> cases cur <;> rfl
  have lenDiv (st : ℕ) :
      (deterministicCode (laterDivision.emit st)).length=237 := by rfl
  have optLength (cur : Bool) : (optionalRow trace cur).length=optionalRowLength trace := by
    cases trace <;> cases cur <;> rfl
  have cycleLength : (cycleBody trace).length=optionalRowLength trace+237 := by
    change (optionalRow trace false).length+laterDivision.length=optionalRowLength trace+237
    rw [optLength]
    rfl
  have cycleCode (st : ℕ) :
      (deterministicCode ((cycleBody trace).emit st)).length=(cycleBody trace).length := by
    have split : deterministicCode ((cycleBody trace).emit st) =
        deterministicCode ((optionalRow trace false).emit st) ++
          deterministicCode (laterDivision.emit (st+(optionalRow trace false).length)) := by
      simp [cycleBody,seq,deterministicCode]
    rw [split,List.length_append,lenOpt,lenDiv,cycleLength]
  have loopLength : (tailLoop trace).length=tailExit trace := by
    change (cycleBody trace).length+2=optionalRowLength trace+239
    rw [cycleLength,Nat.add_assoc]
  have loopCode :
      (deterministicCode ((tailLoop trace).emit pc)).length=(tailLoop trace).length := by
    simp only [tailLoop,loopUntil,deterministicCode,List.map_cons,List.map_append,List.length_cons,
      List.length_append,List.length_map,List.length_cons,List.length_nil]
    have h := cycleCode (pc+1)
    simp only [deterministicCode,List.length_map] at h
    rw [h]
  have rowLength : (signedRowBlock false).length=85 := rfl
  have rowCode (st : ℕ) : (deterministicCode ((signedRowBlock false).emit st)).length=
      (signedRowBlock false).length := by rfl
  obtain ⟨loop,emitEnd⟩ := occurs_seq loc loopCode
  obtain ⟨test,body,back⟩ := occurs_loop loop (cycleCode _)
  obtain ⟨emit,division⟩ := occurs_seq body ((lenOpt _ false).trans (optLength false).symm)
  obtain ⟨last,zero⟩ := occurs_seq emitEnd (rowCode _)
  refine ⟨?_,emit,?_,?_,?_,?_⟩
  · rw [cycleLength,Nat.add_assoc] at test
    exact test
  · simpa only [optLength,Nat.add_assoc] using division
  · simpa only [cycleLength,Nat.add_assoc] using back
  · simpa only [loopLength] using last
  · simpa only [loopLength,rowLength,Nat.add_assoc] using zero

def extendedTailClock (W x d : ℕ) : ℕ :=
  euclidMachineClock x d + coefficientReplayClock W 80 200 (180*W) x d

theorem tailClock_zero (W x : ℕ) :
    extendedTailClock W x 0=1+180*W := by
  rw [extendedTailClock,euclidMachineClock,dif_pos rfl,coefficientReplayClock,dif_pos rfl]

theorem tailClock_step (W x d : ℕ) (nz : d ≠ 0) :
    extendedTailClock W x d =
      actualRoundClock x d+80*W*(x.size-d.size+1)+200*W+
        extendedTailClock W d (x%d) := by
  unfold extendedTailClock
  rw [euclidMachineClock,dif_neg nz,coefficientReplayClock,dif_neg nz]
  ring

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety InverseMachine ExtendedMachine SignedTrace

theorem optionalPrevious_run (P : Program) (pc A x d W B base head : ℕ) (m : Memory)
    (r t s : WordTriple) (c : PairedCoefficients) (past : List ℤ) (trace : Bool)
    (loc : Occurs P pc (optionalRow trace false)) (old : CoreState m x d W B r t s c)
    (buffer : TraceBuffer m base head past) (order : d ≤ x)
    (xWidth : x.size+2 ≤ W) (rootWidth : A.size+2 ≤ W) (mag : MagnitudesLE A c)
    (large : 259+15*W ≤ base)
    (room : base+((past++optionalEntries trace (c.previousRow x)).flatMap serializeInteger).length ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+optionalRowLength trace,out⟩ (90*W) B ∧
      CoreState out x d W B r t s c ∧
      TraceBuffer out base head (past++optionalEntries trace (c.previousRow x)) ∧
      (∀ i, 259 ≤ i → i < base → out i=m i) := by
  cases trace
  · have idle : BoundedPath P ⟨pc,m⟩ ⟨pc,m⟩ (90*W) B :=
      boundedPath_mono (idleBounded old.safe) (Nat.zero_le _)
    exact ⟨m,by simpa [optionalRowLength] using idle,old,by simpa [optionalEntries] using buffer,
      fun _ _ _ => rfl⟩
  · obtain ⟨out,path,live,buf,frame⟩ :=
      appendPrevious_run P pc x d W B base head A m r t s c past loc old buffer
        order xWidth rootWidth mag large (by simpa [optionalEntries] using room)
    refine ⟨out,boundedPath_mono path (by omega),live,by simpa [optionalEntries] using buf,?_⟩
    intro i lo hi
    exact frame.bank _ (by omega) (by omega)

theorem optionalCurrent_run (P : Program) (pc A x d W B base head : ℕ) (m : Memory)
    (r t s : WordTriple) (c : PairedCoefficients) (past : List ℤ) (trace : Bool)
    (loc : Occurs P pc (optionalRow trace true)) (old : CoreState m x d W B r t s c)
    (buffer : TraceBuffer m base head past) (order : d ≤ x)
    (xWidth : x.size+2 ≤ W) (rootWidth : A.size+2 ≤ W) (mag : MagnitudesLE A c)
    (large : 259+15*W ≤ base)
    (room : base+((past++optionalEntries trace (c.currentRow d)).flatMap serializeInteger).length ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+optionalRowLength trace,out⟩ (90*W) B ∧
      TraceBuffer out base head (past++optionalEntries trace (c.currentRow d)) := by
  cases trace
  · have idle : BoundedPath P ⟨pc,m⟩ ⟨pc,m⟩ (90*W) B :=
      boundedPath_mono (idleBounded old.safe) (Nat.zero_le _)
    exact ⟨m,by simpa [optionalRowLength] using idle,by simpa [optionalEntries] using buffer⟩
  · obtain ⟨out,path,_,buf⟩ :=
      appendCurrent_run P pc x d W B base head A m r t s c past loc old buffer
        order xWidth rootWidth mag large (by simpa [optionalEntries] using room)
    exact ⟨out,boundedPath_mono path (by omega),by simpa [optionalEntries] using buf⟩

set_option maxHeartbeats 2300000 in
theorem extendedTail_run (P : Program) (pc A D W B base head x d : ℕ) (trace : Bool) (m : Memory)
    (r t s : WordTriple) (c : PairedCoefficients) (past : List ℤ)
    (location : Occurs P pc (tailBlock trace)) (old : CoreState m x d W B r t s c)
    (buffer : TraceBuffer m base head past) (inputOrder : D ≤ A) (xBound : x ≤ A) (order : d ≤ x)
    (rootWidth : W=A.size+2) (mag : MagnitudesLE A c) (det : PairDeterminants A D x d c)
    (large : 259+15*W ≤ base) (bankRoom : 259+15*W ≤ B)
    (room : base+((past++rowStream trace x d c).flatMap serializeInteger).length ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+(tailExit trace+85+optionalRowLength trace),out⟩
        (extendedTailClock W x d) B ∧
      TraceBuffer out base head (past++rowStream trace x d c) := by
  have loc := tailPlaces location
  have root : A.size+2 ≤ W := by omega
  have wOne : 1 ≤ W := by omega
  induction d using Nat.strong_induction_on generalizing x m r t s c past with
  | h d ih =>
    have xWidth : x.size+2 ≤ W := by have h := Nat.size_le_size xBound; omega
    by_cases zero : d=0
    · subst d
      rw [rowStream_zero,tailClock_zero]
      rw [rowStream_zero] at room
      have enter : step P ⟨pc,m⟩ = some ⟨pc+tailExit trace,m⟩ := by
        unfold step
        rw [loc.test]
        simp [ANTLocal.IntRAM.read,comparison,old.ready.divWidth,Nat.size_zero]
      let next := past++rowEntries (c.previousRow x)
      have remaining : base+((next++optionalEntries trace (c.currentRow 0)).flatMap serializeInteger).length ≤ B := by
        simpa only [next,List.append_assoc] using room
      have here : base+(next.flatMap serializeInteger).length ≤ B := rowRoom_prefix remaining
      obtain ⟨mid,emit,live,midBuffer,_⟩ :=
        appendPrevious_run P (pc+tailExit trace) x 0 W B base head A m r t s c past
          loc.last old buffer order xWidth root mag large here
      obtain ⟨out,last,finished⟩ := optionalCurrent_run P (pc+(tailExit trace+85)) A x 0 W B base head
        mid r t s c next trace loc.zero live midBuffer order xWidth root mag large remaining
      have emit' : BoundedPath P ⟨pc+tailExit trace,m⟩ ⟨pc+(tailExit trace+85),mid⟩
          (63+27*W) B := by simpa only [Nat.add_assoc] using emit
      have now := boundedPath_trans (unchangedStep enter old.safe) (boundedPath_trans emit' last)
      refine ⟨out,?_,by simpa only [next,List.append_assoc] using finished⟩
      exact boundedPath_mono (by simpa only [Nat.add_assoc] using now) (by omega)
    · have pos := Nat.pos_of_ne_zero zero
      have small := Nat.mod_lt x pos
      have enter : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
        unfold step
        rw [loc.test]
        simp [ANTLocal.IntRAM.read,comparison,old.ready.divWidth,(Nat.size_pos.mpr pos).ne']
      let next := past++optionalEntries trace (c.previousRow x)
      have remaining : base+((next++rowStream trace d (x%d) (c.advance (x/d))).flatMap serializeInteger).length ≤ B := by
        rw [rowStream_step trace x d c pos] at room
        simpa only [next,List.append_assoc] using room
      have here : base+(next.flatMap serializeInteger).length ≤ B := rowRoom_prefix remaining
      obtain ⟨mid,emit,live,midBuffer,_⟩ :=
        optionalPrevious_run P (pc+1) A x d W B base head m r t s c past trace loc.emitRow old
          buffer order xWidth root mag large here
      obtain ⟨after,division,updated,afterBuffer⟩ :=
        laterDivision_run P (pc+(1+optionalRowLength trace)) A D x d W B base head mid r t s c next
          loc.calculate live midBuffer large pos order xWidth bankRoom rootWidth inputOrder det
      have atLoop : step P ⟨pc+(optionalRowLength trace+238),after⟩=some ⟨pc,after⟩ := by
        unfold step
        rw [loc.again]
        rfl
      have nextMag := (determinants_magnitudes A D x d A c pos order le_rfl inputOrder det).2
      have nextDet := determinants_advance A D x d c det
      obtain ⟨out,later,last⟩ := ih (x%d) small d after r.rotate t.rotate s.rotate
        (c.advance (x/d)) next updated afterBuffer (order.trans xBound) small.le nextMag nextDet remaining
      rw [rowStream_step trace x d c pos,tailClock_step W x d zero]
      refine ⟨out,?_,by simpa only [next,List.append_assoc] using last⟩
      let k := x.size-d.size+1
      let w := d.size+1
      have logged : BoundedPath P ⟨pc+1,m⟩ ⟨pc+(1+optionalRowLength trace),mid⟩ (90*W) B :=
        by simpa only [Nat.add_assoc] using emit
      have changed : BoundedPath P ⟨pc+(1+optionalRowLength trace),mid⟩ ⟨pc+(optionalRowLength trace+238),after⟩
          ((23+13*w+k*(23+32*w))+(51+40*W+k*(24+46*W))) B := by
        rw [show pc+(optionalRowLength trace+238)=pc+(1+optionalRowLength trace)+237 by omega]
        exact division
      have joined := boundedPath_trans (unchangedStep enter old.safe)
        (boundedPath_trans logged (boundedPath_trans changed
          (boundedPath_trans (unchangedStep atLoop updated.safe) later)))
      let rest := extendedTailClock W d (x%d)
      apply boundedPath_mono joined
      unfold actualRoundClock
      change 1+(90*W+(((23+13*w+k*(23+32*w))+(51+40*W+k*(24+46*W)))+(1+rest))) ≤
        22+13*w+k*(20+32*w)+80*W*k+200*W+rest
      have bit : 27*k ≤ 34*W*k := Nat.mul_le_mul_right _ (by omega)
      nlinarith only [bit,(show 54 ≤ 70*W by omega)]

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4.ExtendedEuclid
open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing
open ANTLocal.RandomIntRAM (deterministicCode)
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety InverseMachine ExtendedMachine SignedTrace

/-- One deterministic bit RAM with either every Euclidean row or just the
gcd and two signed Bézout coefficients as its output. -/
def positiveExtendedBody (trace : Bool) : Program :=
  let o := optionalRowLength trace
  (deterministicCode ((setup false).emit 0)).take 9 ++
    deterministicCode (bankBootBlock.emit 9) ++
    deterministicCode (inverseSetupBlock.emit 21) ++
    deterministicCode (expandedBootBlock.emit 36) ++
    deterministicCode (traceInitBlock.emit 44) ++
    deterministicCode ((optionalRow trace false).emit 51) ++
    deterministicCode (firstDivision.emit (51+o)) ++
    deterministicCode ((tailBlock trace).emit (153+o)) ++
    deterministicCode (signedFinishBlock.emit (477+3*o)) ++ [.halt]

structure PositiveExtendedLocations (P : Program) (trace : Bool) : Prop where
  boot : ExtendedBootLocations P
  firstRow : Occurs P 51 (optionalRow trace false)
  first : Occurs P (51+optionalRowLength trace) firstDivision
  tail : Occurs P (153+optionalRowLength trace) (tailBlock trace)
  finish : Occurs P (477+3*optionalRowLength trace) signedFinishBlock
  halt : P.getD (495+3*optionalRowLength trace) .halt=.halt

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3700000 in
theorem positiveExtended_locations (trace : Bool) :
    PositiveExtendedLocations (positiveExtendedBody trace) trace := by
  have boots : ExtendedBootLocations (positiveExtendedBody trace) := by
    constructor
    · intro i hi
      cases trace <;> interval_cases i <;> rfl
    · cases trace <;> exact placed_slice _ _ _ rfl rfl rfl
    · cases trace <;> exact placed_slice _ _ _ rfl rfl rfl
    · cases trace <;> exact placed_slice _ _ _ rfl rfl rfl
    · cases trace <;> exact placed_slice _ _ _ rfl rfl rfl
  refine ⟨boots,?_,?_,?_,?_,?_⟩
  · cases trace <;> exact placed_slice _ _ _ rfl rfl rfl
  · cases trace <;> exact placed_slice _ _ _ rfl rfl rfl
  · cases trace <;> exact placed_slice _ _ _ rfl rfl rfl
  · cases trace <;> exact placed_slice _ _ _ rfl rfl rfl
  · cases trace <;> rfl

set_option maxHeartbeats 3300000 in
theorem positiveExtended_certificate (trace : Bool) :
    PositiveExtendedCertificate trace (positiveExtendedBody trace) 5000 1048576 := by
  intro a b pos order
  let P := positiveExtendedBody trace
  let o := optionalRowLength trace
  let W := a.size+2
  let B := serializedEnvelope a b
  let base := traceStorage a
  let header := a.size
  let target := extendedEuclidOutput trace a b
  let firstRows := optionalEntries trace (PairedCoefficients.initial.previousRow a)
  let more := rowStream trace b (a%b) (PairedCoefficients.afterFirst (a/b))
  have loc : PositiveExtendedLocations P trace := positiveExtended_locations trace
  have buffered : base+(target.flatMap serializeInteger).length+1≤B :=
    extendedStorage_room trace a b order
  have spaced : 259+15*W≤base := extendedStorage_spaced a
  have room : 259+15*W≤B := by omega
  have reconstructed : firstRows++more=target := by
    change optionalEntries trace (PairedCoefficients.initial.previousRow a) ++
      rowStream trace b (a%b) (PairedCoefficients.afterFirst (a/b)) = extendedEuclidOutput trace a b
    rw [←rowStream_initial trace a b,rowStream_step trace a b _ pos,initial_advance]
  have roomAll : base+((firstRows++more).flatMap serializeInteger).length≤B := by
    rw [reconstructed]
    omega
  have roomFirst : base+(firstRows.flatMap serializeInteger).length≤B := rowRoom_prefix roomAll
  obtain ⟨m,boot,initial,emptyBuffer,clear⟩ :=
    positiveExtended_boot P a b pos order loc.boot room (by omega)
  have magInitial : MagnitudesLE a PairedCoefficients.initial := by
    have p : 1≤a := by omega
    simp [MagnitudesLE,PairedCoefficients.initial,p]
  obtain ⟨original,firstRow,ready,loggedPrefix,keep⟩ :=
    optionalPrevious_run P 51 a a b W B base header m (remainderAllocated W)
      (tAllocated W) (sAllocated W) PairedCoefficients.initial [] trace loc.firstRow
      initial emptyBuffer order le_rfl le_rfl magInitial spaced (by simpa using roomFirst)
  have saved : TraceBuffer original base header firstRows := by simpa only [List.nil_append] using loggedPrefix
  have zeroT : ∀ i < W, original ((tAllocated W).previous+i)=0 := by
    intro i hi
    change original (259+9*W+i)=0
    exact (keep _ (by omega) (by omega)).trans (clear i hi)
  obtain ⟨n,first,live,lastPrefix⟩ :=
    firstDivision_run P (51+o) a b W B base header original (remainderAllocated W)
      (tAllocated W) (sAllocated W) firstRows loc.first ready zeroT saved spaced pos order le_rfl room
  have remainderOrder : a%b≤b := (Nat.mod_lt a pos).le
  have det := first_determinants a b
  have mag : MagnitudesLE a (PairedCoefficients.afterFirst (a/b)) := by
    have p : 1≤a := by omega
    simpa only [max_eq_right p] using first_magnitudes a b pos order
  have tailEntry : 51+o+102=153+o := by omega
  rw [tailEntry] at first
  obtain ⟨z,steps,finished⟩ :=
    extendedTail_run P (153+o) a b W B base header b (a%b) trace n (remainderAllocated W).rotate
      (tAllocated W).rotate (sAllocated W).swapInputs (PairedCoefficients.afterFirst (a/b))
      firstRows loc.tail live lastPrefix order order remainderOrder rfl mag det spaced room roomAll
  have finishEntry : 153+o+(tailExit trace+85+optionalRowLength trace)=477+3*o := by
    change 153+o+(o+239+85+o)=477+3*o
    omega
  rw [finishEntry] at steps
  rw [reconstructed] at finished
  obtain ⟨width,tail,layout⟩ := extendedOutput_canonicalHead trace a b
  have finishRoom : base+2+tail.length+1≤B := by
    change (target.flatMap serializeInteger)=0::(width:ℤ)::tail at layout
    rw [layout] at buffered
    simp only [List.length_cons] at buffered
    omega
  obtain ⟨out,drain,correct⟩ :=
    signedFinish_run P (477+3*o) base header width B target tail z loc.finish
      (by omega) finished layout (boundedPath_final steps) finishRoom
  have finishExit : 477+3*o+18=495+3*o := by omega
  rw [finishExit] at drain
  have whole : BoundedPath P ⟨0,inputMemory (EuclidInput a b)⟩ ⟨495+3*o,out⟩
      (extendedBodyClock a b tail.length) B :=
    boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans boot firstRow) first) steps) drain
  obtain ⟨fuel,ticks,path,safe⟩ := whole
  exact ⟨fuel,⟨495+3*o,out⟩,ticks.trans (extendedBodyClock_product_le a b tail.length pos order
    (extendedOutput_tail_length_le trace a b width tail order layout)),path,loc.halt,correct,safe⟩

end ANT.Ch4.ExtendedEuclid
end

@[expose] public section
namespace ANT.Ch4
open ANTLocal ANTLocal.IntRAM ExtendedEuclid

/-- The source extended Euclidean trace, including its two signed coefficient columns, is computed
by a single bit-RAM program in time proportional to the product of the input bit lengths. -/
theorem extended_euclid_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ a b : ℕ, b ≤ a →
        ComputesWithin program [(a : ℤ), (b : ℤ)] (Euclid.triples a b)
          (K * (bitLength a : ℝ) * (bitLength b : ℝ)) C d := by
  refine ⟨guardedExtendedEuclid true (positiveExtendedBody true),5038,by norm_num,1048576,2,by decide,?_⟩
  simpa [extendedEuclidOutput, AdaptiveDivision.EuclidInput] using
    universal_guarded_extended true (positiveExtendedBody true) 5000 1048576
      (by decide) (positiveExtended_certificate true)

/-- The source algorithm returns the gcd and its two Bézout coefficients. -/
theorem extended_euclid_output_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ a b : ℕ, b ≤ a →
        let row := Euclid.result a b
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(row.r : ℤ), row.s, row.t]
          (K * (bitLength a : ℝ) * (bitLength b : ℝ)) C d := by
  refine ⟨guardedExtendedEuclid false (positiveExtendedBody false),5038,by norm_num,1048576,2,by decide,?_⟩
  simpa [extendedEuclidOutput, AdaptiveDivision.EuclidInput] using
    universal_guarded_extended false (positiveExtendedBody false) 5000 1048576
      (by decide) (positiveExtended_certificate false)

end ANT.Ch4
end
