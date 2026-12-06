/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_5_1
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! This chapter entry re-exports its original declarations from `ReasLib.ANTLocalIntegration.Ch4.Theorem_4_1_2`. -/

#check @ANT.Ch4.euclidDivisionWork
#check @ANT.Ch4.euclidDivisionWork_le

@[expose] public section

namespace ANT.Ch4
open ANTLocal ANTLocal.IntRAM

private theorem width_of_pos {x : ℕ} (hp : 0 < x) : bitLength (x : ℤ) = x.size := by
  unfold bitLength
  rw [Int.natAbs_natCast]
  exact max_eq_right (Nat.size_pos.mpr hp)

private theorem skipped_prefix (a b : ℕ) (hb : 0 < b) (hab : b ≤ a) :
    a / 2^(a.size-b.size + 1) < b := by
  have w₁ : b.size ≤ a.size := Nat.size_le_size hab
  have w₂ : 0 < b.size := Nat.size_pos.mpr hb
  have low : 2^(b.size-1) ≤ b := Nat.lt_size.mp (by omega)
  have exponent : a.size = (a.size-b.size + 1) + (b.size-1) := by omega
  have upper := Nat.lt_size_self a
  rw [exponent, pow_add] at upper
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr <|
    upper.trans_le (by
      rw [Nat.mul_comm b]
      exact Nat.mul_le_mul_left _ low)

/-- Columns above `len(a)-len(b) + 1` can be copied directly into the
initial remainder of restoring binary division. The remaining number
of columns is at most twice the actual quotient width. -/
theorem euclidean_division_column_width (a b : ℕ) (hb : 0 < b) (hab : b ≤ a) :
    let t := bitLength (a : ℤ) - bitLength (b : ℤ) + 1
    a / 2^t < b ∧ t ≤ 2 * bitLength ((a / b : ℕ) : ℤ) := by
  have ha := hb.trans_le hab
  have qpos := Nat.div_pos hab hb
  simp only [width_of_pos ha, width_of_pos hb, width_of_pos qpos]
  refine ⟨skipped_prefix a b hb hab, ?_⟩
  have next := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))
  have q := Nat.lt_size_self (a/b)
  have bound : a < 2^(b.size + (a/b).size) := by
    rw [pow_add]
    exact next.trans_le (by
      rw [Nat.mul_comm (a/b).succ b]
      exact Nat.mul_le_mul (Nat.lt_size_self b).le q)
  have sz := Nat.size_le.mpr bound
  have qb := Nat.size_pos.mpr qpos
  omega

private theorem trace_length_min (a b : ℕ) : 2 ≤ (Euclid.trace a b).length := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases z : b = 0
    · subst b; rw [Euclid.trace]; simp
    · rw [Euclid.trace]
      simp only [z, ↓reduceDIte, List.length_cons, List.length_map]
      have := ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero z)) b
      omega

private theorem successive_input_widths (a b j : ℕ) (hab : b ≤ a)
    (hj : j < Euclid.divisions a b) :
    0 < Euclid.r a b (j + 1) ∧ Euclid.r a b (j + 1) ≤ Euclid.r a b j := by
  induction b using Nat.strong_induction_on generalizing a j with
  | h b ih =>
    have hb : 0 < b := by
      by_contra! hn
      have z : b = 0 := by omega
      subst b
      simp [Euclid.divisions, Euclid.trace] at hj
    let F (r : Euclid.Row) := Euclid.Row.mk r.r r.t (r.s-(a/b:ℕ) * r.t)
    have trace : Euclid.trace a b = ⟨a, 1, 0⟩ :: (Euclid.trace b (a % b)).map F := by
      rw [Euclid.trace, dif_neg hb.ne']
    have shift (k : ℕ) : Euclid.r a b (k + 1) = Euclid.r b (a % b) k := by
      change (((Euclid.trace a b).getD (k + 1) ⟨0, 0, 0⟩).r)= _
      rw [trace]
      change (((Euclid.trace b (a % b)).map F).getD k ⟨0, 0, 0⟩).r =
        ((Euclid.trace b (a % b)).getD k ⟨0, 0, 0⟩).r
      rw [show (⟨0, 0, 0⟩:Euclid.Row) = F ⟨0, 0, 0⟩ by simp [F], List.getD_map]
      have zero : F ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by simp [F]
      rw [zero]
    cases j with
    | zero =>
      rw [shift]
      have here : Euclid.r a b 0 = a := by simp [Euclid.r, Euclid.row, trace]
      have there : Euclid.r b (a % b) 0 = b := by
        unfold Euclid.r Euclid.row
        rw [Euclid.trace]
        split <;> rfl
      simpa [here, there] using And.intro hb hab
    | succ j =>
      rw [shift, shift]
      have d : Euclid.divisions a b = Euclid.divisions b (a % b) + 1 := by
        unfold Euclid.divisions
        rw [trace, List.length_cons, List.length_map]
        have := trace_length_min b (a % b)
        omega
      have rem := Nat.mod_lt a hb
      exact ih _ rem _ j rem.le (by omega)

/-- Sum of the active restoring-division columns over every division in the
actual Euclidean trace. The divisor width multiplies the number of columns
spent on comparison, shifting and subtraction. -/
def euclidRestoringColumns (a b : ℕ) : ℕ :=
  ((List.range (Euclid.divisions a b)).map fun j =>
    bitLength (Euclid.r a b (j + 1)) *
      (bitLength (Euclid.r a b j) - bitLength (Euclid.r a b (j + 1)) + 1)).sum

/-- Width-adaptive restoring division has an instruction budget proportional
to the source's product of input widths after summing over the full trace. -/
theorem euclid_restoring_columns_le (a b : ℕ) (hab : b ≤ a) :
    euclidRestoringColumns a b ≤ 6 * bitLength a * bitLength b := by
  have point (j : ℕ) (hj : j ∈ List.range (Euclid.divisions a b)) :
      bitLength (Euclid.r a b (j + 1)) *
          (bitLength (Euclid.r a b j) - bitLength (Euclid.r a b (j + 1)) + 1) ≤
      2 * (bitLength (Euclid.r a b (j + 1)) * bitLength (Euclid.q a b (j + 1))) := by
    obtain ⟨positive, order⟩ := successive_input_widths a b j hab (List.mem_range.mp hj)
    have width := (euclidean_division_column_width _ _ positive order).2
    have quot : Euclid.q a b (j + 1) = Euclid.r a b j / Euclid.r a b (j + 1) := by
      simp [Euclid.q]
    rw [quot]
    calc
      _ ≤ bitLength (Euclid.r a b (j + 1)) *
          (2 * bitLength ((Euclid.r a b j / Euclid.r a b (j + 1) : ℕ):ℤ)) :=
        Nat.mul_le_mul_left _ width
      _ = _ := by ring
  have termwise {l : List ℕ} {f g : ℕ → ℕ} (hle : ∀ j ∈ l, f j ≤ g j) :
      (l.map f).sum ≤ (l.map g).sum := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hle x (by simp)) (ih (fun j hj => hle j (by simp [hj])))
  have sum_twice (l : List ℕ) (f : ℕ → ℕ) : (l.map (fun j => 2 * f j)).sum = 2 * (l.map f).sum := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.mul_add]
  have stepA := termwise point
  rw [sum_twice] at stepA
  have stepB := Nat.mul_le_mul_left 2 (euclidDivisionWork_le a b hab)
  exact stepA.trans (stepB.trans_eq (by ring))

end ANT.Ch4

namespace ANT.Ch4.ScalarEuclid

open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine

private theorem split_run (P : Program) (s : State) (x y : ℕ) :
    run P s (x + y) = (run P s x).bind (fun v => run P v y) := by
  induction y with
  | zero => cases run P s x <;> rfl
  | succ y ih => rw [Nat.add_succ, run, ih]; simp [Option.bind_assoc, run]

private theorem run_join {P : Program} {s t v : State} {x y : ℕ}
    (left : run P s x = some t) (right : run P t y = some v) :
    run P s (x + y) = some v := by
  rw [split_run, left]
  exact right

private theorem next_run {P : Program} {s t v : State} {x : ℕ}
    (p : run P s x = some t) (q : step P t = some v) : run P s (x + 1) = some v := by
  simp [run, p, q]

private def update (m : Memory) (k : ℕ) (x : ℤ) := Function.update m k x

private theorem cell_bound {m : Memory} {k bound : ℕ} {z : ℤ}
    (bm : ∀ i, (m i).natAbs ≤ bound) (bz : z.natAbs ≤ bound) :
    ∀ i, (update m k z i).natAbs ≤ bound := by
  intro i
  by_cases e : i = k
  · subst i; simpa [update] using bz
  · simpa [update, Function.update_of_ne e] using bm i

/-- The scalar input decoder only evaluates a digit prefix when the final
decoded input fits the supplied machine cell bound. -/
def scalarDecoder (pc : ℕ) : Program :=
  [.branch .eq (.direct 4) (.direct 5) (pc + 5),
   .arithmetic .sub (.direct 4) (.constant 1) (.direct 4),
   .arithmetic .add (.direct 1) (.direct 1) (.direct 1),
   .arithmetic .add (.direct 1) (.indirect 4) (.direct 1),
   .branch .eq (.constant 0) (.constant 0) pc]

private theorem decodeOne (P : Program) (pc low k a x B : ℕ) (m : Memory)
    (loc : ∀ i < 5, P.getD (pc + i) .halt = (scalarDecoder pc).getD i .halt)
    (sep : 6 ≤ low) (ptr : m 4 = (low + k + 1 : ℕ)) (base : m 5 = low)
    (value : m 1 = a) (bit : m (low + k) = x) (cap : 2 * a + x ≤ B)
    (mem : ∀ i, (m i).natAbs ≤ B) :
    ∃ n, run P ⟨pc, m⟩ 5 = some ⟨pc, n⟩ ∧ n 1 = ((2 * a + x : ℕ):ℤ) ∧
      n 4 = (low + k : ℕ) ∧ n 5 = low ∧ (∀ i, 6 ≤ i → n i = m i) ∧
      ∀ elapsed ≤ 5, ∀ u, run P ⟨pc, m⟩ elapsed = some u →
        ∀ i, (u.memory i).natAbs ≤ B := by
  let s := update m 4 (low + k : ℕ)
  let t := update s 1 (2 * a : ℕ)
  let u := update t 1 (2 * a + x : ℕ)
  have e0 : P.getD pc .halt = (scalarDecoder pc).getD 0 .halt := by
    simpa only [Nat.add_zero] using loc 0 (by decide)
  have e1 := loc 1 (by decide)
  have e2 := loc 2 (by decide)
  have e3 := loc 3 (by decide)
  have e4 := loc 4 (by decide)
  have ne : m 4 ≠ m 5 := by rw [ptr, base]; omega
  have r1 : run P ⟨pc, m⟩ 1 = some ⟨pc + 1, m⟩ := by
    change step P ⟨pc, m⟩ = _
    rw [step, e0]
    simp [scalarDecoder, IntRAM.read, comparison, ne]
  have r2 : run P ⟨pc, m⟩ 2 = some ⟨pc + 2, s⟩ := by
    apply next_run r1
    rw [step, e1]
    have drop : (low:ℤ) + k + 1-1 = (low:ℤ) + k := by ring
    simp [scalarDecoder, IntRAM.read, address, arithmetic, ptr, s, update, drop]
  have r3 : run P ⟨pc, m⟩ 3 = some ⟨pc + 3, t⟩ := by
    apply next_run r2
    rw [step, e2]
    simp [scalarDecoder, IntRAM.read, address, arithmetic, t, s, update, value, two_mul]
  have r4 : run P ⟨pc, m⟩ 4 = some ⟨pc + 4, u⟩ := by
    apply next_run r3
    rw [step, e3]
    have readPtr : t 4 = (low + k : ℕ) := by simp [t, s, update]
    have readDigit : t (low + k) = x := by
      simp [t, s, update, Function.update_of_ne (show low + k ≠ 1 by omega),
        Function.update_of_ne (show low + k ≠ 4 by omega), bit]
    have nonnegative : 0 ≤ (low:ℤ) + k := by positivity
    have converted : ((low:ℤ) + k).toNat = low + k := by omega
    simp [scalarDecoder, IntRAM.read, address, arithmetic, readPtr, nonnegative, converted,
      readDigit, u, t, s, update, bit, Function.update_of_ne (show low + k ≠ 1 by omega),
      Function.update_of_ne (show low + k ≠ 4 by omega)]
  have r5 : run P ⟨pc, m⟩ 5 = some ⟨pc, u⟩ := by
    apply next_run r4
    rw [step, e4]
    simp [scalarDecoder, IntRAM.read, comparison]
  have boundS : ∀ i, (s i).natAbs ≤ B := cell_bound (z:=((low + k:ℕ):ℤ)) mem (by
    have bk := mem 4; rw [ptr, Int.natAbs_natCast] at bk
    rw [Int.natAbs_natCast]; omega)
  have boundT : ∀ i, (t i).natAbs ≤ B := cell_bound (z:=((2 * a:ℕ):ℤ)) boundS (by
    rw [Int.natAbs_natCast]; omega)
  have boundU : ∀ i, (u i).natAbs ≤ B := cell_bound (z:=((2 * a + x:ℕ):ℤ)) boundT (by
    rw [Int.natAbs_natCast]; exact cap)
  refine ⟨u, r5, by simp [u, update], by simp [u, t, s, update], by simp [u, t, s, update, base], ?_, ?_⟩
  · intro i hi
    simp [u, t, s, update, Function.update_of_ne (show i ≠ 1 by omega), Function.update_of_ne (show i ≠ 4 by omega)]
  · intro j bj z path
    interval_cases j
    · cases path; exact mem
    · rw [r1] at path; cases path; exact mem
    · rw [r2] at path; cases path; exact boundS
    · rw [r3] at path; cases path; exact boundT
    · rw [r4] at path; cases path; exact boundU
    · rw [r5] at path; cases path; exact boundU

/-- Actual backwards scan of a little-endian digit array with a scalar output.
The largest possible prefix is the final value, so the contract supplies
all intermediate register and memory bounds. -/
theorem decode_scalar_run (P : Program) (pc low a B : ℕ) (m : Memory) (xs : List ℕ)
    (loc : ∀ i < 5, P.getD (pc + i) .halt = (scalarDecoder pc).getD i .halt)
    (sep : 6 ≤ low) (ptr : m 4 = (low + xs.length:ℕ)) (base : m 5 = low) (value : m 1 = a)
    (bits : ∀ i (hi : i < xs.length), m (low + i) = xs[i])
    (cap : Nat.ofDigits 2 xs + 2^xs.length * a ≤ B) (mem : ∀ i, (m i).natAbs ≤ B) :
    ∃ n, run P ⟨pc, m⟩ (5 * xs.length + 1) = some ⟨pc + 5, n⟩ ∧
      n 1 = (Nat.ofDigits 2 xs + 2^xs.length * a : ℕ) ∧
      (∀ i, 6 ≤ i → n i = m i) ∧
      ∀ elapsed ≤ 5 * xs.length + 1, ∀ u, run P ⟨pc, m⟩ elapsed = some u →
        ∀ i, (u.memory i).natAbs ≤ B := by
  induction xs using List.reverseRecOn generalizing a m with
  | nil =>
    have name : P.getD pc .halt = (scalarDecoder pc).getD 0 .halt := by
      simpa only [Nat.add_zero] using loc 0 (by decide)
    have stepOut : run P ⟨pc, m⟩ 1 = some ⟨pc + 5, m⟩ := by
      change step P ⟨pc, m⟩ = _
      rw [step, name]
      have same : m 4 = m 5 := by simpa [base] using ptr
      simp [scalarDecoder, IntRAM.read, comparison, same]
    refine ⟨m, by simpa using stepOut, by simpa [Nat.ofDigits_nil] using value, fun _ _ => rfl, ?_⟩
    intro elapsed le u path
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at le
    interval_cases elapsed
    · cases path; exact mem
    · rw [stepOut] at path; cases path; exact mem
  | append_singleton xs x ih =>
    have clock : 5 * (xs++[x]).length + 1 = 5 + (5 * xs.length + 1) := by
      simp [Nat.mul_succ]; omega
    have data : m (low + xs.length) = x := by
      simpa [List.getElem_append_right] using bits xs.length (by simp)
    have p4 : m 4 = (low + xs.length + 1 : ℕ) := by simpa [Nat.add_assoc] using ptr
    let a' := 2 * a + x
    have eq : Nat.ofDigits 2 xs + 2^xs.length * a' =
        Nat.ofDigits 2 (xs++[x]) + 2^(xs++[x]).length * a := by
      rw [Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_append, List.length_singleton, pow_succ]
      unfold a'; ring
    have nextCap : Nat.ofDigits 2 xs + 2^xs.length * a' ≤ B := eq ▸ cap
    have small : a' ≤ B := by
      have power : 1 ≤ 2^xs.length := by
        have positive : 0 < 2^xs.length := by positivity
        omega
      have aL := Nat.mul_le_mul_right a' power
      omega
    obtain ⟨mid, path, a1, a4, a5, same, bounds⟩ := decodeOne P pc low xs.length a x B m loc sep
      p4 base value data small mem
    have bm := bounds 5 le_rfl _ path
    have remaining (i : ℕ) (hi : i < xs.length) : mid (low + i) = xs[i] := by
      rw [same _ (by omega), bits i (by simp;omega), List.getElem_append_left hi]
    obtain ⟨out, full, readout, frame, limit⟩ := ih a' mid a4 a5 a1 remaining nextCap bm
    refine ⟨out, ?_, readout.trans (congrArg Int.ofNat eq), fun i hi => (frame i hi).trans (same i hi), ?_⟩
    · rw [clock]; exact run_join path full
    · intro elapsed le u r
      by_cases h : elapsed ≤ 5
      · exact bounds _ h _ r
      · have split : elapsed = 5 + (elapsed-5) := by omega
        rw [split, split_run, path] at r
        exact limit _ (by rw [clock] at le; omega) _ r

open TwoSquaresMachine.Assembly (setup)
open TwoSquaresMachine.InputRelocation (setup_relocates)
open TwoSquaresMachine.BankLayout (relocated_generator)

def relocationCode : Program :=
  (RandomIntRAM.deterministicCode ((setup false).emit 0)).take 9

/-- Relocate the input before allocating scratch registers, then read the
canonical encoding of the second natural number into register 1. -/
def divisorInitialization : Program :=
  relocationCode ++
  [.arithmetic .add (.direct 258) (.constant 260) (.direct 5),
   .arithmetic .add (.direct 5) (.indirect 5) (.direct 4),
   .arithmetic .add (.direct 5) (.constant 1) (.direct 5),
   .arithmetic .add (.direct 4) (.constant 1) (.direct 4),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 1)] ++
  scalarDecoder 14

private theorem extend_run {P Q : Program}
    (fetch : ∀ i < P.length, P.getD i .halt = Q.getD i .halt)
    {s u : State} {ticks : ℕ} (actual : run P s ticks = some u) :
    run Q s ticks = some u := by
  induction ticks generalizing u with
  | zero => exact actual
  | succ k ih =>
    rw [run] at actual ⊢
    cases prev : run P s k with
    | none => simp [prev] at actual
    | some v =>
      rw [ih prev]
      rw [prev] at actual
      change step P v = some u at actual
      change step Q v = some u
      have lower : v.pc < P.length := by
        by_contra! h
        have get : P.getD v.pc .halt=.halt :=
          List.getD_eq_default _ _ h
        rw [step, get] at actual
        cases actual
      rw [step, fetch _ lower] at actual
      rw [step]
      exact actual

private theorem relocation_prefix (Q : Program)
    (loc : ∀ i < 9, Q.getD i .halt = (RandomIntRAM.deterministicCode ((setup false).emit 0)).getD i .halt)
    (args : List ℤ) (a b : ℕ) (args_eq : args=[(a:ℤ), (b:ℤ)]) :
    let n := (serialize args).length
    let ticks := 4 + (5 * (n-2) + 1)
    ∃ out, run Q ⟨0, inputMemory args⟩ ticks = some ⟨9, out⟩ ∧
      out 258 = (binaryDigits a).length ∧
      (∀ i, 2 ≤ i → i < n → out (i + 256) = inputMemory args i) ∧
      ∀ elapsed ≤ ticks, ∀ s, run Q ⟨0, inputMemory args⟩ elapsed = some s →
        ∀ i, (s.memory i).natAbs ≤ 4096 * (n + 1) := by
  subst args
  have short : ∀ i < 9, relocationCode.getD (0 + i) .halt =
      (RandomIntRAM.deterministicCode ((setup false).emit 0)).getD i .halt := by
    intro i h
    simp only [relocationCode, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
  obtain ⟨u, last, _, _, first, copy⟩ := setup_relocates relocationCode 0 false (a:ℤ) (b:ℤ) short
  let n := (serialize [(a:ℤ), (b:ℤ)]).length
  let ticks := 4 + (5 * (n-2) + 1)
  change run relocationCode ⟨0, inputMemory [(a:ℤ), (b:ℤ)]⟩ ticks = some ⟨9, u⟩ at last
  have len : relocationCode.length ≤ 9 := by simp [relocationCode]
  have keep (i : ℕ) (hi : i < relocationCode.length) :
      relocationCode.getD i .halt = Q.getD i .halt :=
    by simpa only [Nat.zero_add] using (short i (by omega)).trans (loc i (by omega)).symm
  refine ⟨u, extend_run keep last, by simpa using first, copy, ?_⟩
  intro elapsed le s path i
  have has : ∃ v, run relocationCode ⟨0, inputMemory [(a:ℤ), (b:ℤ)]⟩ elapsed = some v := by
    have decomp : ticks = elapsed + (ticks-elapsed) := by omega
    rw [decomp, split_run] at last
    cases endAt : run relocationCode ⟨0, inputMemory [(a:ℤ), (b:ℤ)]⟩ elapsed with
    | none => simp [endAt] at last
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, pathv⟩ := has
  have ex := extend_run keep pathv
  have same : v = s := Option.some.inj (ex.symm.trans path)
  subst s
  have av : run attemptProgram ⟨0, inputMemory [(a:ℤ), (b:ℤ)]⟩ elapsed = some v := by
    apply extend_run _ pathv
    intro j hj
    have cert (t : Fin 9) : attemptProgram.getD t.val .halt =
        (RandomIntRAM.deterministicCode ((setup false).emit 0)).getD t.val .halt := by
      fin_cases t <;> rfl
    simpa only [Nat.zero_add] using (short j (by omega)).trans (cert ⟨j, by omega⟩).symm
  have bound := SetupWords.attempt_relocation_store_bound (a:ℤ) (b:ℤ) elapsed v le av i
  change elapsed ≤ 4 + (5 * (n-2) + 1) at le
  change _ ≤ 4096 * (n + 1)
  change _ ≤ 512 * (n + elapsed + 1) at bound
  omega

private theorem initialize_bounds (P : Program) (wa wb B : ℕ) (m : Memory)
    (loc : ∀ i < 19, P.getD i .halt = divisorInitialization.getD i .halt)
    (first : m 258 = wa) (second : m (260 + wa) = wb)
    (cap : 261 + wa + wb ≤ B) (bm : ∀ i, (m i).natAbs ≤ B) :
    ∃ q, run P ⟨9, m⟩ 5 = some ⟨14, q⟩ ∧
      q 4 = (261 + wa + wb:ℕ) ∧ q 5 = (261 + wa:ℕ) ∧ q 1 = 0 ∧
      (∀ (i : ℕ), 6 ≤ i → q i = m i) ∧
      ∀ elapsed ≤ 5, ∀ v, run P ⟨9, m⟩ elapsed = some v → ∀ i, (v.memory i).natAbs ≤ B := by
  let m1 := update m 5 (260 + wa:ℕ)
  let m2 := update m1 4 (260 + wa + wb:ℕ)
  let m3 := update m2 5 (261 + wa:ℕ)
  let m4 := update m3 4 (261 + wa + wb:ℕ)
  let m5 := update m4 1 0
  have R1 : run P ⟨9, m⟩ 1 = some ⟨10, m1⟩ := by
    change step P ⟨9, m⟩ = _
    rw [step, loc 9 (by decide), show divisorInitialization.getD 9 .halt =
      .arithmetic .add (.direct 258) (.constant 260) (.direct 5) by rfl]
    simp [IntRAM.read, arithmetic, address, first, m1, update, add_comm]
  have R2 : run P ⟨9, m⟩ 2 = some ⟨11, m2⟩ := by
    apply next_run R1
    rw [step, loc 10 (by decide), show divisorInitialization.getD 10 .halt =
      .arithmetic .add (.direct 5) (.indirect 5) (.direct 4) by rfl]
    have conv : (260 + (wa:ℤ)).toNat = 260 + wa := by omega
    have cap : 0 ≤ 260 + (wa:ℤ) := by positivity
    simp [IntRAM.read, arithmetic, address, m2, m1, update,
      conv, cap, second, Function.update_of_ne (show 260 + wa ≠ 5 by omega)]
  have R3 : run P ⟨9, m⟩ 3 = some ⟨12, m3⟩ := by
    apply next_run R2
    rw [step, loc 11 (by decide), show divisorInitialization.getD 11 .halt =
      .arithmetic .add (.direct 5) (.constant 1) (.direct 5) by rfl]
    simp [IntRAM.read, arithmetic, address, m3, m2, m1, update] <;> ring
  have R4 : run P ⟨9, m⟩ 4 = some ⟨13, m4⟩ := by
    apply next_run R3
    rw [step, loc 12 (by decide), show divisorInitialization.getD 12 .halt =
      .arithmetic .add (.direct 4) (.constant 1) (.direct 4) by rfl]
    simp [IntRAM.read, arithmetic, address, m4, m3, m2, update] <;> ring
  have R5 : run P ⟨9, m⟩ 5 = some ⟨14, m5⟩ := by
    apply next_run R4
    rw [step, loc 13 (by decide), show divisorInitialization.getD 13 .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.direct 1) by rfl]
    simp [IntRAM.read, arithmetic, address, m5, update]
  have B1 : ∀ i, (m1 i).natAbs ≤ B := cell_bound (z:=((260 + wa:ℕ):ℤ)) bm (by rw [Int.natAbs_natCast]; omega)
  have B2 : ∀ i, (m2 i).natAbs ≤ B := cell_bound (z:=((260 + wa + wb:ℕ):ℤ)) B1 (by rw [Int.natAbs_natCast]; omega)
  have B3 : ∀ i, (m3 i).natAbs ≤ B := cell_bound (z:=((261 + wa:ℕ):ℤ)) B2 (by rw [Int.natAbs_natCast]; omega)
  have B4 : ∀ i, (m4 i).natAbs ≤ B := cell_bound (z:=((261 + wa + wb:ℕ):ℤ)) B3 (by rw [Int.natAbs_natCast]; omega)
  have B5 : ∀ i, (m5 i).natAbs ≤ B := cell_bound B4 (by simp)
  refine ⟨m5, R5, by simp [m5, m4, update], by simp [m5, m4, m3, update], by simp [m5, update], ?_, ?_⟩
  · intro i hi
    simp [m5, m4, m3, m2, m1, update, Function.update_of_ne (show i ≠ 1 by omega),
      Function.update_of_ne (show i ≠ 4 by omega), Function.update_of_ne (show i ≠ 5 by omega)]
  · intro j hj v path
    interval_cases j
    · cases path; exact bm
    · rw [R1] at path; cases path; exact B1
    · rw [R2] at path; cases path; exact B2
    · rw [R3] at path; cases path; exact B3
    · rw [R4] at path; cases path; exact B4
    · rw [R5] at path; cases path; exact B5

/-- Starting with the textbook's binary input encoding, the actual prefix
relocates both arguments and decodes the divisor. The returned cell bound
also bounds every intermediate state, including relocation and decoding. -/
theorem canonical_divisor_initialization (P : Program) (a b B : ℕ)
    (loc : ∀ i < 19, P.getD i .halt = divisorInitialization.getD i .halt)
    (hB : b ≤ B)
    (hN : 4096 * ((serialize [(a:ℤ), (b:ℤ)]).length + 1) ≤ B) :
    let args : List ℤ := [(a:ℤ), (b:ℤ)]
    let n := (serialize args).length
    let ticks := (4 + (5 * (n-2) + 1)) + 5 + (5 * (binaryDigits b).length + 1)
    ∃ out, run P ⟨0, inputMemory args⟩ ticks = some ⟨19, out⟩ ∧
      out 1 = b ∧ out 258 = (binaryDigits a).length ∧
      (∀ (i : ℕ), 2 ≤ i → i < n → out (i + 256) = inputMemory args i) ∧
      ∀ elapsed ≤ ticks, ∀ v, run P ⟨0, inputMemory args⟩ elapsed = some v →
        ∀ i, (v.memory i).natAbs ≤ B := by
  dsimp only
  have reloc (i : ℕ) (hi : i < 9) : P.getD i .halt =
      (RandomIntRAM.deterministicCode ((setup false).emit 0)).getD i .halt := by
    rw [loc i (by omega)]
    have all (i : Fin 9) : divisorInitialization.getD i.val .halt =
        (RandomIntRAM.deterministicCode ((setup false).emit 0)).getD i.val .halt := by
      fin_cases i <;> rfl
    exact all ⟨i, hi⟩
  let aBits := binaryDigits a
  let bBits := binaryDigits b
  let n := (serialize [(a:ℤ), (b:ℤ)]).length
  let t := 4 + (5 * (n-2) + 1)
  let t' := 5 * bBits.length + 1
  obtain ⟨m, path, lenA, frame, scope⟩ := relocation_prefix P reloc _ a b rfl
  change run P ⟨0, inputMemory [(a:ℤ), (b:ℤ)]⟩ t = some ⟨9, m⟩ at path
  have memoryA (i : ℕ) := (scope t le_rfl _ path i).trans hN
  obtain ⟨lenB, digits⟩ := relocated_generator (a:ℤ) (b:ℤ) m frame
  have sizes : n = aBits.length + bBits.length + 5 := by
    simp [n, aBits, bBits, serialize, serializeInteger]; omega
  have room : 261 + aBits.length + bBits.length ≤ B := by
    change 4096 * (n + 1) ≤ B at hN
    omega
  obtain ⟨pre, iPath, ptr, base, zero, keep, iBound⟩ := initialize_bounds P aBits.length bBits.length B m loc
    lenA (by simpa [aBits, bBits] using lenB) room memoryA
  let low := 261 + aBits.length
  have les : ∀ i < 5, P.getD (14 + i) .halt = (scalarDecoder 14).getD i .halt := by
    intro i hi
    rw [loc _ (by omega)]
    have all (j : Fin 5) : divisorInitialization.getD (14 + j.val) .halt =
        (scalarDecoder 14).getD j.val .halt := by fin_cases j <;> rfl
    exact all ⟨i, hi⟩
  have readout (i : ℕ) (hi : i < bBits.length) : pre (low + i) = bBits[i] := by
    rw [keep _ (by dsimp [low]; omega)]
    simpa [aBits, bBits, low, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using digits i hi
  have decode : Nat.ofDigits 2 bBits = b := by
    by_cases z : b = 0
    · simp [bBits, binaryDigits, z, Nat.ofDigits]
    · simp [bBits, binaryDigits, z, Nat.ofDigits_digits]
  obtain ⟨out, decodePath, readB, unchanged, dBound⟩ :=
    decode_scalar_run P 14 low 0 B pre bBits les (by dsimp [low]; omega) ptr base
      (by simpa) readout (by simpa [decode] using hB) (iBound 5 le_rfl _ iPath)
  have full := run_join (run_join path iPath) decodePath
  refine ⟨out, full, by simpa [decode] using readB, ?_, ?_, ?_⟩
  · rw [unchanged _ (by decide), keep _ (by decide)]
    exact lenA
  · intro i lo hi
    rw [unchanged _ (by omega), keep _ (by omega)]
    exact frame _ lo hi
  · intro elapsed before v r i
    by_cases early : elapsed ≤ t
    · exact (scope _ early _ r i).trans hN
    · by_cases middle : elapsed ≤ t + 5
      · have eq : elapsed = t + (elapsed-t) := by omega
        rw [eq, split_run, path] at r
        exact iBound _ (by omega) _ r i
      · have eq : elapsed = (t + 5) + (elapsed-(t + 5)) := by omega
        rw [eq, split_run, run_join path iPath] at r
        exact dBound _ (by change elapsed ≤ t + 5 + t' at before; change _≤t'; omega) _ r i

/-- The part of Euclid's program for a positive divisor fitting a
scalar cell. The dividend remains in its relocated binary cells and the
gcd is left in cell 0 for the output encoder. -/
def scalarDivisorGcdProgram : Program :=
  divisorInitialization ++
  [.arithmetic .add (.constant 259) (.constant 0) (.direct 5),
   .arithmetic .add (.direct 258) (.direct 5) (.direct 4),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 0)] ++
  remainderCode 22 ++ code 30 ++ [.halt]

/-- The canonical-input scalar-divisor path halts with the correct gcd, and
its reachable cells fit an explicit bound depending only on the divisor
and the length of the input. A large dividend is never decoded to a cell. -/
theorem scalar_divisor_gcd_from_input (a b B : ℕ) (positive : 0 < b) (room : 2 * b ≤ B)
    (space : 4096 * ((serialize [(a:ℤ), (b:ℤ)]).length + 1) ≤ B) :
    let args : List ℤ := [(a:ℤ), (b:ℤ)]
    let n := (serialize args).length
    let ticks := (4 + (5 * (n-2) + 1)) + 5 + (5 * (binaryDigits b).length + 1) + 3+
      ((8 * (binaryDigits a).length + 1) + (7 * Euclid.divisions (a % b) b + 1))
    ∃ out, run scalarDivisorGcdProgram ⟨0, inputMemory args⟩ ticks = some ⟨37, out⟩ ∧
      scalarDivisorGcdProgram.getD 37 .halt = .halt ∧
      out 0 = Nat.gcd a b ∧
      ∀ elapsed ≤ ticks, ∀ v, run scalarDivisorGcdProgram ⟨0, inputMemory args⟩ elapsed = some v →
        ∀ i, (v.memory i).natAbs ≤ B := by
  dsimp only
  let P := scalarDivisorGcdProgram
  let args : List ℤ := [(a:ℤ), (b:ℤ)]
  let n := (serialize args).length
  let xs := binaryDigits a
  let t := (4 + (5 * (n-2) + 1)) + 5 + (5 * (binaryDigits b).length + 1)
  have fetch (i : ℕ) (hi : i < 19) : P.getD i .halt = divisorInitialization.getD i .halt := by
    have each (j : Fin 19) : P.getD j.val .halt = divisorInitialization.getD j.val .halt := by
      fin_cases j <;> rfl
    exact each ⟨i, hi⟩
  obtain ⟨m, path, db, wa, copy, bound⟩ := canonical_divisor_initialization P a b B fetch (by omega) space
  change run P ⟨0, inputMemory args⟩ t = some ⟨19, m⟩ at path
  have initial := bound _ le_rfl _ path
  let m1 := update m 5 259
  let m2 := update m1 4 (259 + xs.length:ℕ)
  let m3 := update m2 0 0
  have u1 : run P ⟨19, m⟩ 1 = some ⟨20, m1⟩ := by
    change step P ⟨19, m⟩ = _
    rw [step, show P.getD 19 .halt=.arithmetic .add (.constant 259) (.constant 0) (.direct 5) by rfl]
    simp [IntRAM.read, address, arithmetic, m1, update]
  have u2 : run P ⟨19, m⟩ 2 = some ⟨21, m2⟩ := by
    apply next_run u1
    rw [step, show P.getD 20 .halt=.arithmetic .add (.direct 258) (.direct 5) (.direct 4) by rfl]
    simp [IntRAM.read, address, arithmetic, m1, m2, update, wa, xs, add_comm]
  have u3 : run P ⟨19, m⟩ 3 = some ⟨22, m3⟩ := by
    apply next_run u2
    rw [step, show P.getD 21 .halt=.arithmetic .add (.constant 0) (.constant 0) (.direct 0) by rfl]
    simp [IntRAM.read, address, arithmetic, m3, update]
  have sizes : n = xs.length + (binaryDigits b).length + 5 := by
    simp [n, args, xs, serialize, serializeInteger];omega
  have B1 : ∀ i, (m1 i).natAbs ≤ B := cell_bound (z:=259) initial (by
    change 4096 * (n + 1) ≤ B at space
    norm_num;omega)
  have B2 : ∀ i, (m2 i).natAbs ≤ B := cell_bound (z:=((259 + xs.length:ℕ):ℤ)) B1 (by
    change 4096 * (n + 1) ≤ B at space
    rw [Int.natAbs_natCast];omega)
  have B3 : ∀ i, (m3 i).natAbs ≤ B := cell_bound B2 (by simp)
  have scan (i : ℕ) (hi : i < (remainderCode 22).length) :
      P.getD (22 + i) .halt = (remainderCode 22).getD i .halt := by
    have each (j : Fin 8) : P.getD (22 + j.val) .halt = (remainderCode 22).getD j.val .halt := by
      fin_cases j <;> rfl
    exact each ⟨i, hi⟩
  have inner (i : ℕ) (hi : i < (code (22 + 8)).length) :
      P.getD (22 + 8 + i) .halt = (code (22 + 8)).getD i .halt := by
    have each (j : Fin 7) : P.getD (30 + j.val) .halt = (code 30).getD j.val .halt := by
      fin_cases j <;> rfl
    exact each ⟨i, hi⟩
  have original : serialize args = (2:ℤ)::0::(xs.length:ℤ)::
      (xs.map Int.ofNat ++ serializeInteger b) := by
    simp [args, xs, serialize, serializeInteger]
  have atCells (i : ℕ) (hi : i < xs.length) : m3 (259 + i) = xs[i] := by
    have frame : m3 (259 + i) = m (259 + i) := by
      simp [m3, m2, m1, update, Function.update_of_ne (show 259 + i ≠ 0 by omega),
        Function.update_of_ne (show 259 + i ≠ 4 by omega), Function.update_of_ne (show 259 + i ≠ 5 by omega)]
    have lt : i + 3 < (serialize args).length := by change i + 3 < n;omega
    rw [frame, show 259 + i = i + 3 + 256 by omega, copy _ (by omega) lt, inputMemory, original]
    change (xs.map Int.ofNat ++ serializeInteger (b:ℤ)).getD i 0 = xs[i]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi : i < (xs.map Int.ofNat).length),
      List.getElem?_eq_getElem hi]
  have bits (z : ℕ) (hz : z∈xs) : z < 2 := by
    by_cases eq : a = 0
    · have zero : z = 0 := by simpa [xs, binaryDigits, eq] using hz
      simp [zero]
    · exact Nat.digits_lt_base (by decide) (by simpa [xs, binaryDigits, eq] using hz)
  have ofDigits : Nat.ofDigits 2 xs = a := by
    by_cases eq : a = 0
    · simp [xs, binaryDigits, eq, Nat.ofDigits]
    · simp [xs, binaryDigits, eq, Nat.ofDigits_digits]
  obtain ⟨out, gcdPath, g, out1, unchanged, last⟩ := digit_array_gcd_run P 22 259 b B m3 xs scan inner
    (by decide) positive room (by simp [m3, update]) (by simp [m3, m2, m1, update, db])
    (by simp [m3, m2, update]) (by simp [m3, m2, m1, update]) bits atCells B3
  rw [ofDigits] at gcdPath g last
  refine ⟨out, run_join (run_join path u3) gcdPath, rfl, g, ?_⟩
  intro elapsed prior v state i
  by_cases e : elapsed ≤ t
  · exact bound _ e _ state i
  · by_cases middle : elapsed ≤ t + 3
    · have add : elapsed = t + (elapsed-t) := by omega
      rw [add, split_run, path] at state
      change run P ⟨19, m⟩ (elapsed-t) = some v at state
      have lt : elapsed-t ≤ 3 := by omega
      generalize hE : elapsed-t = k at state lt
      interval_cases k
      · cases state; exact initial i
      · rw [u1] at state; cases state; exact B1 i
      · rw [u2] at state; cases state; exact B2 i
      · rw [u3] at state; cases state; exact B3 i
    · have add : elapsed = (t + 3) + (elapsed-(t + 3)) := by omega
      rw [add, split_run, run_join path u3] at state
      exact last _ (by
        change elapsed ≤ t + 3 + ((8 * xs.length + 1) + (7 * Euclid.divisions (a % b) b + 1)) at prior
        omega) _ state i

end ANT.Ch4.ScalarEuclid
namespace ANT.Ch4.ScalarOutput

open ANTLocal ANTLocal.IntRAM

/-- Write a nonnegative scalar in the canonical binary format. Indirect
output addresses begin at 3, so the output cannot overwrite loop registers. -/
def code (pc : ℕ) : Program :=
  [.arithmetic .add (.constant 3) (.constant 0) (.direct 1),
   .arithmetic .div (.direct 0) (.constant 2) (.direct 2),
   .arithmetic .mul (.direct 2) (.constant 2) (.direct 2),
   .arithmetic .sub (.direct 0) (.direct 2) (.direct 0),
   .arithmetic .add (.direct 0) (.constant 0) (.indirect 1),
   .arithmetic .div (.direct 2) (.constant 2) (.direct 0),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .branch .gt (.direct 0) (.constant 0) (pc+1),
   .arithmetic .sub (.direct 1) (.constant 3) (.direct 2),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 1),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 0)]

private def Frame (P : Program) (pc : ℕ) : Prop :=
  ∀ i < (code pc).length, P.getD (pc+i) .halt = (code pc).getD i .halt

private def Bounded (m : Memory) (B : ℕ) : Prop :=
  ∀ i, (m i).natAbs ≤ B

private def Between (P : Program) (s : State) (t B : ℕ) : Prop :=
  ∀ elapsed ≤ t, ∀ v, run P s elapsed = some v → Bounded v.memory B

private theorem bound_update {m : Memory} {i B : ℕ} {y : ℤ}
    (hm : Bounded m B) (hy : y.natAbs ≤ B) :
    Bounded (Function.update m i y) B := by
  intro j
  by_cases eq : j=i
  · subst j; simpa using hy
  · simpa [Function.update_of_ne eq] using hm j

private theorem add_run (P : Program) (s : State) (t u : ℕ) :
    run P s (t+u) = (run P s t).bind (fun x => run P x u) := by
  induction u with
  | zero => cases run P s t <;> rfl
  | succ u ih => rw [Nat.add_succ,run,ih]; simp [run,Option.bind_assoc]

private theorem run_join {P : Program} {s v w : State} {t u : ℕ}
    (h : run P s t=some v) (r : run P v u=some w) :
    run P s (t+u)=some w := by rw [add_run,h];exact r

private theorem bound_join {P : Program} {s v : State} {t u B : ℕ}
    (h : run P s t=some v) (left : Between P s t B) (right : Between P v u B) :
    Between P s (t+u) B := by
  intro e he f trace
  by_cases stop : e≤t
  · exact left _ stop _ trace
  · have clock : e=t+(e-t) := by omega
    rw [clock,add_run,h] at trace
    exact right _ (by omega) _ trace

private theorem one_step {P : Program} {s u v : State} {t : ℕ}
    (h : run P s t=some u) (e : step P u=some v) :
    run P s (t+1)=some v := by simp [run,h,e]

private theorem digit_cycle (P : Program) (pc start x B : ℕ) (m : Memory)
    (loc : Frame P pc) (x0 : m 0=x) (rhs : m 1=start)
    (free : 3≤start) (room : start+1≤B) (bound : Bounded m B) :
    ∃ out, run P ⟨pc+1,m⟩ 7 = some ⟨if 0<x/2 then pc+1 else pc+8,out⟩ ∧
      out 0=(x/2:ℕ) ∧ out 1=(start+1:ℕ) ∧ out start=(x%2:ℕ) ∧
      (∀ i, 3 ≤ i → i≠start → out i=m i) ∧ Between P ⟨pc+1,m⟩ 7 B := by
  have cap : x≤B := by simpa [x0] using bound 0
  have reduced : (x:ℤ)-2*(x/2:ℕ) = ((x%2:ℕ):ℤ) := by
    have hx : ((x%2:ℕ):ℤ)+2*(x/2:ℕ)=(x:ℤ) := by exact_mod_cast Nat.mod_add_div x 2
    omega
  push_cast at reduced
  let q := x/2
  let r := x%2
  let m1 := Function.update m 2 (q:ℤ)
  let m2 := Function.update m1 2 (2*q:ℕ)
  let m3 := Function.update m2 0 (r:ℤ)
  let m4 := Function.update m3 start (r:ℤ)
  let m5 := Function.update m4 0 (q:ℤ)
  let m6 := Function.update m5 1 (start+1:ℕ)
  have F1 := loc 1 (by simp [code])
  have F2 := loc 2 (by simp [code])
  have F3 := loc 3 (by simp [code])
  have F4 := loc 4 (by simp [code])
  have F5 := loc 5 (by simp [code])
  have F6 := loc 6 (by simp [code])
  have F7 := loc 7 (by simp [code])
  have quot : Int.fdiv (x:ℤ) 2 = (q:ℤ) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    exact (Int.natCast_ediv ..).symm
  have quot' : Int.fdiv (2*(q:ℤ)) 2 = q := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    omega
  have R1 : run P ⟨pc+1,m⟩ 1 = some ⟨pc+2,m1⟩ := by
    change step P ⟨pc+1,m⟩ = _
    rw [step,F1]
    simp [code,IntRAM.read,address,arithmetic,x0,m1,quot]
  have R2 : run P ⟨pc+1,m⟩ 2 = some ⟨pc+3,m2⟩ := by
    apply one_step R1
    rw [step,F2]
    simp [code,IntRAM.read,address,arithmetic,m2,m1,mul_comm]
  have R3 : run P ⟨pc+1,m⟩ 3 = some ⟨pc+4,m3⟩ := by
    apply one_step R2
    rw [step,F3]
    simp [code,IntRAM.read,address,arithmetic,m3,m2,m1,x0,q,r,reduced]
  have R4 : run P ⟨pc+1,m⟩ 4 = some ⟨pc+5,m4⟩ := by
    apply one_step R3
    rw [step,F4]
    simp [code,IntRAM.read,address,arithmetic,m4,m3,m2,m1,rhs]
  have R5 : run P ⟨pc+1,m⟩ 5 = some ⟨pc+6,m5⟩ := by
    apply one_step R4
    rw [step,F5]
    simp [code,IntRAM.read,address,arithmetic,m5,m4,m3,m2,quot',
      Function.update_of_ne (show 2≠start by omega)]
  have R6 : run P ⟨pc+1,m⟩ 6 = some ⟨pc+7,m6⟩ := by
    apply one_step R5
    rw [step,F6]
    simp [code,IntRAM.read,address,arithmetic,m6,m5,m4,m3,m2,m1,rhs,
      Function.update_of_ne (show 1≠start by omega)]
  have R7 : run P ⟨pc+1,m⟩ 7 = some ⟨if 0<x/2 then pc+1 else pc+8,m6⟩ := by
    apply one_step R6
    rw [step,F7]
    simp [code,IntRAM.read,comparison,m6,m5,q]
    split_ifs <;> omega
  have A1 : Bounded m1 B := bound_update (y:=(q:ℤ)) bound (by
    rw [Int.natAbs_natCast];exact (Nat.div_le_self x 2).trans cap)
  have A2 : Bounded m2 B := bound_update (y:=((2*q:ℕ):ℤ)) A1 (by
    rw [Int.natAbs_natCast]
    have h := (Nat.mul_div_le x 2).trans cap
    simpa [Nat.mul_comm 2,q] using h)
  have A3 : Bounded m3 B := bound_update (y:=(r:ℤ)) A2 (by
    rw [Int.natAbs_natCast]; exact (Nat.mod_le x 2).trans cap)
  have A4 : Bounded m4 B := bound_update (y:=(r:ℤ)) A3 (by
    rw [Int.natAbs_natCast]; exact (Nat.mod_le x 2).trans cap)
  have A5 : Bounded m5 B := bound_update (y:=(q:ℤ)) A4 (by
    rw [Int.natAbs_natCast];exact (Nat.div_le_self x 2).trans cap)
  have A6 : Bounded m6 B := bound_update (y:=((start+1:ℕ):ℤ)) A5 (by
    rw [Int.natAbs_natCast];exact room)
  refine ⟨m6,R7,by simp [m6,m5,q],by simp [m6],?_,?_,?_⟩
  · simp [m6,m5,m4,r,Function.update_of_ne (show start≠0 by omega),
      Function.update_of_ne (show start≠1 by omega)]
  · intro i hi hz
    simp [m6,m5,m4,m3,m2,m1,Function.update_of_ne hz,
      Function.update_of_ne (show i≠0 by omega),Function.update_of_ne (show i≠1 by omega),
      Function.update_of_ne (show i≠2 by omega)]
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
  simp only [binaryDigits,xx,if_false]
  exact Nat.digits_def' (b := 2) (by decide) (Nat.pos_of_ne_zero xx)

private theorem digits_nonempty (x : ℕ) : 0 < (binaryDigits x).length := by
  by_cases z : x=0
  · simp [binaryDigits,z]
  · rw [positive_digits x z]; simp

private theorem write_digits (P : Program) (pc x start B : ℕ) (m : Memory)
    (loc : Frame P pc) (free : 3≤start) (room : start+(binaryDigits x).length≤B)
    (value : m 0=x) (ptr : m 1=start) (bound : Bounded m B) :
    let digs := binaryDigits x
    ∃ out, run P ⟨pc+1,m⟩ (7*digs.length)=some ⟨pc+8,out⟩ ∧
      out 0=0 ∧ out 1=(start+digs.length:ℕ) ∧
      (∀ i (hi : i < digs.length), out (start+i)=digs[i]) ∧
      (∀ i, 3 ≤ i → i < start → out i=m i) ∧
      Between P ⟨pc+1,m⟩ (7*digs.length) B := by
  induction x using Nat.strong_induction_on generalizing start m with
  | h x ih =>
    let q := x/2
    have hroom : start+1≤B := by have := digits_nonempty x;omega
    obtain ⟨u,path,u0,u1,digit,frame,boundU⟩ :=
      digit_cycle P pc start x B m loc value ptr free hroom bound
    by_cases done : q=0
    · have repr : binaryDigits x = [x%2] := by
        by_cases zx : x=0
        · simp [zx,binaryDigits]
        · rw [positive_digits x zx]
          change x/2=0 at done
          simp [done]
      have r' : run P ⟨pc+1,m⟩ 7 = some ⟨pc+8,u⟩ := by
        simpa [q,done] using path
      dsimp only
      refine ⟨u,by simpa [repr] using r',by simpa [q,done] using u0,by simpa [repr] using u1,?_,?_,?_⟩
      · intro i hi
        rw [repr] at hi
        have eq : i=0 := by simpa using hi
        subst i
        simpa [repr] using digit
      · exact fun i lo hi => frame i lo (by omega)
      · simpa [repr] using boundU
    · have xp : 0<x := by dsimp [q] at done; omega
      have qlt : q<x := Nat.div_lt_self xp (by decide)
      have repr : binaryDigits x = x%2 :: binaryDigits q := by
        rw [positive_digits x xp.ne',binaryDigits,if_neg done]
      have path' : run P ⟨pc+1,m⟩ 7 = some ⟨pc+1,u⟩ := by
        have pos : 0<x/2 := Nat.pos_of_ne_zero done
        simpa [pos] using path
      obtain ⟨out,endRun,z0,z1,digits,keep,last⟩ := ih q qlt (start+1) u (by omega)
        (by rw [repr,List.length_cons] at room; omega) u0 u1 (boundU 7 le_rfl _ path')
      have size : 7*(binaryDigits x).length=7+7*(binaryDigits q).length := by
        simp [repr,Nat.mul_succ];omega
      dsimp only
      refine ⟨out,?_,z0,?_,?_,?_,?_⟩
      · rw [size];exact run_join path' endRun
      · simp only [repr,List.length_cons]
        exact z1.trans (congrArg Int.ofNat (by omega))
      · intro i hi
        cases i with
        | zero => simpa [repr] using (keep start free (by omega)).trans digit
        | succ i =>
          have idx : i<(binaryDigits q).length := by rw [repr,List.length_cons] at hi;omega
          rw [show start+(i+1)=start+1+i by omega]
          rw [digits i idx]
          simp [repr]
      · exact fun i lo hi => (keep i lo (by omega)).trans (frame i lo (by omega))
      · rw [size];exact bound_join path' boundU last


/-- Encode a bounded natural scalar as the normal singleton output.
The returned program counter is the first instruction after the encoder. -/
theorem encode_scalar (P : Program) (pc x B : ℕ) (m : Memory)
    (loc : ∀ i < (code pc).length, P.getD (pc + i) .halt = (code pc).getD i .halt)
    (value : m 0 = x) (room : 3 + (binaryDigits x).length ≤ B)
    (safe : ∀ i, (m i).natAbs ≤ B) :
    let ticks := 4 + 7 * (binaryDigits x).length
    ∃ out, run P ⟨pc, m⟩ ticks = some ⟨pc + 11, out⟩ ∧
      outputMatches out [(x : ℤ)] ∧
      ∀ elapsed ≤ ticks, ∀ v, run P ⟨pc,m⟩ elapsed = some v →
        ∀ i, (v.memory i).natAbs ≤ B := by
  let digits := binaryDigits x
  let m1 := Function.update m 1 3
  have A0 := loc 0 (by simp [code])
  have R1 : run P ⟨pc,m⟩ 1 = some ⟨pc + 1, m1⟩ := by
    change step P ⟨pc,m⟩ = _
    rw [step, show P.getD pc .halt = (code pc).getD 0 .halt by simpa using A0]
    simp [code, IntRAM.read,address,arithmetic,m1]
  have B1 : Bounded m1 B := bound_update (y := 3) safe (by norm_num; omega)
  have pref : Between P ⟨pc,m⟩ 1 B := by
    intro e le mem trace
    interval_cases e
    · cases trace; exact safe
    · rw [R1] at trace; cases trace; exact B1
  obtain ⟨u, middle, uz, up, each, _, bmid⟩ :=
    write_digits P pc x 3 B m1 loc (by decide) room (by simp [m1, value]) (by simp [m1]) B1
  change u 1 = ((3 + digits.length : ℕ) : ℤ) at up
  let u1 := Function.update u 2 (digits.length : ℤ)
  let u2 := Function.update u1 1 0
  let u3 := Function.update u2 0 1
  have Fe := loc 8 (by simp [code])
  have Ff := loc 9 (by simp [code])
  have Fg := loc 10 (by simp [code])
  have Ra : run P ⟨pc + 8, u⟩ 1 = some ⟨pc + 9, u1⟩ := by
    change step P ⟨pc + 8,u⟩ = _
    rw [step,Fe]
    simp [code, IntRAM.read,address,arithmetic,u1,up]
  have Rb : run P ⟨pc + 8, u⟩ 2 = some ⟨pc + 10, u2⟩ := by
    apply one_step Ra
    rw [step,Ff]
    simp [code, IntRAM.read,address,arithmetic,u2]
  have Rc : run P ⟨pc + 8, u⟩ 3 = some ⟨pc + 11, u3⟩ := by
    apply one_step Rb
    rw [step,Fg]
    simp [code, IntRAM.read,address,arithmetic,u3]
  have ub : Bounded u B := bmid (7 * digits.length) le_rfl _ middle
  have Ba : Bounded u1 B := bound_update (y := (digits.length : ℤ)) ub (by
    rw [Int.natAbs_natCast]; exact (Nat.le_add_left _ _).trans room)
  have Bb : Bounded u2 B := bound_update (y := 0) Ba (by simp)
  have Bc : Bounded u3 B := bound_update (y := 1) Bb (by norm_num; omega)
  have suffix : Between P ⟨pc + 8,u⟩ 3 B := by
    intro e le s h
    interval_cases e
    · cases h; exact ub
    · rw [Ra] at h; cases h; exact Ba
    · rw [Rb] at h; cases h; exact Bb
    · rw [Rc] at h; cases h; exact Bc
  have ticksEq : 4 + 7 * (binaryDigits x).length = (1 + 7 * digits.length) + 3 := by
    dsimp [digits]; omega
  dsimp only
  rw [ticksEq]
  refine ⟨u3, run_join (run_join R1 middle) Rc, ?_,
    bound_join (run_join R1 middle) (bound_join R1 pref bmid) suffix⟩
  intro i hi
  have rep : serialize [(x : ℤ)] = 1 :: 0 :: (digits.length : ℤ) :: digits.map Int.ofNat := by
    simp [serialize,serializeInteger,digits]
  rw [rep] at hi ⊢
  cases i with
  | zero => simp [u3]
  | succ i =>
    cases i with
    | zero => simp [u3,u2]
    | succ i =>
      cases i with
      | zero => simp [u3,u2,u1]
      | succ i =>
        have small : i < digits.length := by simp at hi; omega
        have read := each i small
        change u3 (i + 3) = (digits.map Int.ofNat).getD i 0
        rw [show u3 (i + 3) = u (i + 3) by
          simp [u3,u2,u1,Function.update_of_ne (show i+3 ≠ 0 by omega),
            Function.update_of_ne (show i+3 ≠ 1 by omega),Function.update_of_ne (show i+3 ≠ 2 by omega)]]
        rw [show i + 3 = 3 + i by omega,read]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small, digits]

end ANT.Ch4.ScalarOutput
namespace ANT.Ch4.ScalarEuclid

open ANTLocal ANTLocal.IntRAM

/-- The bounded-divisor Euclidean path followed by canonical binary output. -/
def scalarDivisorSerializedProgram : Program :=
  scalarDivisorGcdProgram.take 37 ++ ScalarOutput.code 37 ++ [.halt]

private theorem append_execution {P Q : Program}
    (fetch : ∀ pc, P.getD pc .halt ≠ .halt → P.getD pc .halt = Q.getD pc .halt)
    {s v : State} {ticks : ℕ} (path : run P s ticks = some v) :
    run Q s ticks = some v := by
  induction ticks generalizing v with
  | zero => exact path
  | succ k ih =>
    rw [run] at path ⊢
    cases previous : run P s k with
    | none => simp [previous] at path
    | some m =>
      rw [ih previous]
      rw [previous] at path
      change step P m = some v at path
      change step Q m = some v
      have driven : P.getD m.pc .halt ≠ .halt := by
        intro stop
        rw [step, stop] at path
        cases path
      rw [step, fetch _ driven] at path
      rw [step]
      exact path

private theorem replace_scalar_halt (i : ℕ) (active : scalarDivisorGcdProgram.getD i .halt ≠ .halt) :
    scalarDivisorGcdProgram.getD i .halt = scalarDivisorSerializedProgram.getD i .halt := by
  have length : scalarDivisorGcdProgram.length = 38 := by decide
  have src : i < 38 := by
    by_contra! h
    exact active (List.getD_eq_default _ _ (by omega))
  have cells (j : Fin 38) :
      scalarDivisorGcdProgram.getD j.val .halt = .halt ∨
        scalarDivisorGcdProgram.getD j.val .halt = scalarDivisorSerializedProgram.getD j.val .halt := by
    fin_cases j <;> first | (right; rfl) | (left; rfl)
  exact (cells ⟨i,src⟩).resolve_left active

private theorem binary_length (x : ℕ) : (binaryDigits x).length = bitLength (x : ℤ) := by
  by_cases zero : x = 0
  · simp [zero,binaryDigits,bitLength]
  · simp only [binaryDigits,if_neg zero,Nat.digits_two_eq_bits,List.length_map,
      Nat.size_eq_bits_len,bitLength,Int.natAbs_natCast]
    exact (max_eq_right (Nat.size_pos.mpr (Nat.pos_of_ne_zero zero))).symm

/-- Unlike the scalar-register contract, this contract includes the normal
serialized output and a final halt. Storage is linear in the encoded input
length whenever the positive divisor meets the stated scalar bound. -/
theorem scalar_divisor_gcd_executes (a b : ℕ) (positive : 0 < b)
    (room : 2 * b ≤ 4096 * ((serialize [(a : ℤ), (b : ℤ)]).length + 1)) :
    let input : List ℤ := [(a : ℤ), (b : ℤ)]
    let n := (serialize input).length
    let pre := (4 + (5 * (n-2) + 1)) + 5 + (5 * (binaryDigits b).length + 1) + 3 +
      ((8 * (binaryDigits a).length + 1) + (7 * Euclid.divisions (a % b) b + 1))
    let encode := 4 + 7 * (binaryDigits (Nat.gcd a b)).length
    Executes scalarDivisorSerializedProgram input [(Nat.gcd a b : ℤ)]
      (pre + encode + 1) 4096 1 := by
  let input : List ℤ := [(a : ℤ), (b : ℤ)]
  let n := (serialize input).length
  let B := 4096 * (n + 1)
  let pre := (4 + (5 * (n-2) + 1)) + 5 + (5 * (binaryDigits b).length + 1) + 3 +
    ((8 * (binaryDigits a).length + 1) + (7 * Euclid.divisions (a % b) b + 1))
  let g := a.gcd b
  let enc := 4 + 7 * (binaryDigits g).length
  let s : State := ⟨0,inputMemory input⟩
  obtain ⟨m,source,_,hm,baseBound⟩ := scalar_divisor_gcd_from_input a b B positive room le_rfl
  change run scalarDivisorGcdProgram s pre = some ⟨37,m⟩ at source
  let P := scalarDivisorSerializedProgram
  have here : run P s pre = some ⟨37,m⟩ := append_execution replace_scalar_halt source
  have ub (i : ℕ) : (m i).natAbs ≤ B := baseBound pre le_rfl _ source i
  have fit : 3 + (binaryDigits g).length ≤ B := by
    have upper : g ≤ b := Nat.gcd_le_right a positive
    have le : (binaryDigits g).length ≤ (binaryDigits b).length := by
      rw [binary_length,binary_length]
      exact max_le_max le_rfl (Nat.size_le_size upper)
    have sz : n = (binaryDigits a).length + (binaryDigits b).length + 5 := by
      simp [n,input,serialize,serializeInteger];omega
    dsimp [B]
    omega
  have fetch (i : ℕ) (hi : i < (ScalarOutput.code 37).length) :
      P.getD (37+i) .halt = (ScalarOutput.code 37).getD i .halt := by
    have e (j : Fin 11) : P.getD (37+j.val) .halt = (ScalarOutput.code 37).getD j.val .halt := by
      fin_cases j <;> rfl
    exact e ⟨i, by simpa [ScalarOutput.code] using hi⟩
  obtain ⟨out,suffix,encoded,encBound⟩ := ScalarOutput.encode_scalar P 37 g B m fetch hm fit ub
  change run P ⟨37,m⟩ enc = some ⟨48,out⟩ at suffix
  change Executes P input [(g : ℤ)] (pre + enc + 1) 4096 1
  refine ⟨pre+enc, ⟨48,out⟩, rfl, run_join here suffix, rfl, encoded, ?_⟩
  intro j hj v r i
  have bound : (v.memory i).natAbs ≤ B := by
    by_cases first : j ≤ pre
    · cases path : run scalarDivisorGcdProgram s j with
      | none =>
        have dead (k : ℕ) : run scalarDivisorGcdProgram s (j+k) = none := by
          rw [split_run,path]; rfl
        have contradiction := dead (pre - j)
        rw [Nat.add_sub_of_le first,source] at contradiction
        cases contradiction
      | some v0 =>
        have same : run P s j = some v0 := append_execution replace_scalar_halt path
        change run P s j = some v at r
        rw [same] at r
        cases r
        exact baseBound j first _ path i
    · have eq : j = pre + (j-pre) := by omega
      change run P s j = some v at r
      rw [eq,split_run,here] at r
      exact encBound _ (by change _ ≤ enc; omega) _ r i
  exact bound.trans (by simp only [pow_one]; change B ≤ 4096 * (n+j+1); dsimp [B]; omega)

end ANT.Ch4.ScalarEuclid

namespace ANT.Ch4.ScalarEuclid
open ANTLocal ANTLocal.IntRAM

private theorem divisions_le_columns (a b : ℕ) : Euclid.divisions a b ≤ euclidRestoringColumns a b := by
  let f := fun j : ℕ =>
    bitLength (Euclid.r a b (j+1)) *
      (bitLength (Euclid.r a b j) - bitLength (Euclid.r a b (j+1)) + 1)
  have positive (j : ℕ) : 0 < f j := by
    unfold f
    apply Nat.mul_pos
    · simp [bitLength]
    · omega
  have count (xs : List ℕ) : xs.length ≤ (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons head rest ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have := positive head
      omega
  simpa [euclidRestoringColumns,f] using count (List.range (Euclid.divisions a b))

private theorem modulo_first_divisions (a b : ℕ) (hb : 0 < b) :
    Euclid.divisions (a % b) b = Euclid.divisions b (a % b) + 1 := by
  unfold Euclid.divisions
  conv_lhs => rw [Euclid.trace]
  rw [dif_neg hb.ne', List.length_cons, List.length_map, Nat.mod_mod]
  have := trace_length_min b (a%b)
  omega

private theorem width_mono {a b : ℕ} (h : a ≤ b) : bitLength (a : ℤ) ≤ bitLength (b : ℤ) := by
  unfold bitLength
  simpa only [Int.natAbs_natCast] using max_le_max le_rfl (Nat.size_le_size h)

/-- For the bounded-divisor branch the full halting execution, including
decoding and encoding, satisfies the source's product-of-bit-lengths bound. -/
theorem scalar_divisor_gcd_computes (a b : ℕ) (positive : 0 < b) (order : b ≤ a)
    (room : 2 * b ≤ 4096 * ((serialize [(a : ℤ), (b : ℤ)]).length + 1)) :
    ComputesWithin scalarDivisorSerializedProgram [(a : ℤ), (b : ℤ)] [(Nat.gcd a b : ℤ)]
      (128 * (bitLength a : ℝ) * (bitLength b : ℝ)) 4096 1 := by
  let input : List ℤ := [(a : ℤ), (b : ℤ)]
  let n := (serialize input).length
  let wa := bitLength (a : ℤ)
  let wb := bitLength (b : ℤ)
  have lena : (binaryDigits a).length = wa := binary_length a
  have lenb : (binaryDigits b).length = wb := binary_length b
  have ha : 1 ≤ wa := by simp [wa,bitLength]
  have hb : 1 ≤ wb := by simp [wb,bitLength]
  have pwa : wa ≤ wa*wb := by
    simpa using Nat.mul_le_mul_left wa hb
  have pwb : wb ≤ wa*wb := by
    simpa using Nat.mul_le_mul_right wb ha
  have ppos : 1 ≤ wa*wb := ha.trans pwa
  have inputSize : n = wa + wb + 5 := by
    simp [n,input,serialize,serializeInteger,lena,lenb]
    omega
  have divBound : Euclid.divisions (a % b) b ≤ 6 * (wa * wb) + 1 := by
    have hmod := (Nat.mod_lt a positive).le
    have each := (divisions_le_columns b (a%b)).trans (euclid_restoring_columns_le b (a%b) hmod)
    have lim : bitLength ((a%b : ℕ) : ℤ) ≤ wa :=
      width_mono ((Nat.mod_le a b))
    have d : Euclid.divisions b (a%b) ≤ 6 * wb * wa :=
      each.trans (Nat.mul_le_mul_left _ lim)
    rw [modulo_first_divisions a b positive]
    have e : 6*wb*wa = 6*(wa*wb) := by ring
    omega
  have outputSize : (binaryDigits (Nat.gcd a b)).length ≤ wb := by
    rw [binary_length]
    exact width_mono (Nat.gcd_le_right a positive)
  obtain proof := scalar_divisor_gcd_executes a b positive room
  dsimp only at proof
  refine ⟨_,?_,proof⟩
  have clock : (4 + (5*(n-2)+1)) + 5 + (5*(binaryDigits b).length+1) + 3 +
      ((8*(binaryDigits a).length+1)+(7*Euclid.divisions (a%b) b+1)) +
      (4+7*(binaryDigits (a.gcd b)).length)+1 ≤ 128*wa*wb := by
    rw [inputSize,lena,lenb]
    have target : 128*wa*wb = 128*(wa*wb) := by ring
    omega
  exact_mod_cast clock

end ANT.Ch4.ScalarEuclid

end

@[expose] public section

namespace ANT.Ch4.AdaptiveDivision
open ANTLocal ANTLocal.IntRAM

/-- Emit the next quotient bit and retain the reduced remainder. The argument
`state` stores the quotient and remainder of the already scanned prefix. -/
def restoreBit (b bit : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  let d := 2 * state.2 + bit
  if d < b then (2 * state.1, d) else (2 * state.1 + 1, d - b)

theorem restoreBit_correct (b bit q r : ℕ) (hr : r < b) (hbit : bit < 2) :
    let out := restoreBit b bit (q,r)
    2 * (q*b+r) + bit = out.1*b+out.2 ∧ out.2 < b := by
  have doubled : 2*r+bit < 2*b := by omega
  dsimp [restoreBit]
  split
  · rename_i small
    constructor
    · ring
    · exact small
  · rename_i large
    have enough : b ≤ 2*r+bit := Nat.le_of_not_gt large
    have sum : (2*r+bit-b)+b = 2*r+bit := Nat.sub_add_cancel enough
    constructor
    · rw [Nat.add_mul]
      have double : 2 * (q*b+r) + bit = (2*q)*b+(2*r+bit) := by ring
      rw [double]
      omega
    · omega

/-- The next input digit splits the next prefix into twice the preceding
prefix and a binary digit. This is the input relation needed by one RAM round. -/
theorem nextPrefix (a j : ℕ) :
    a / 2^j = 2 * (a / 2^(j+1)) + (a / 2^j) % 2 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div (a / 2^j) 2).symm.trans (Nat.add_comm _ _)

def restoreLowBits (a b : ℕ) : ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | 0, state => state
  | j+1, state => restoreLowBits a b j (restoreBit b ((a / 2^j) % 2) state)

/-- Scan just the remaining low columns. A caller can seed the high prefix
directly instead of repeating columns whose quotient bits would all be zero. -/
theorem restoreLowBits_correct (a b : ℕ) (j : ℕ) (q r : ℕ)
    (inputPrefix : a / 2^j = q*b+r) (hr : r < b) :
    let out := restoreLowBits a b j (q,r)
    a = out.1*b+out.2 ∧ out.2 < b := by
  induction j generalizing q r with
  | zero =>
      simpa [restoreLowBits] using And.intro inputPrefix hr
  | succ j ih =>
      let bit := (a / 2^j) % 2
      let state := restoreBit b bit (q,r)
      have hbit : bit < 2 := Nat.mod_lt _ (by decide)
      have step : 2*(q*b+r) + bit = state.1*b+state.2 ∧ state.2 < b :=
        restoreBit_correct b bit q r hr hbit
      have next : a / 2^j = state.1*b+state.2 := by
        rw [nextPrefix a j, inputPrefix]
        exact step.1
      simpa [restoreLowBits, state, bit] using ih state.1 state.2 next step.2

private theorem quotient_remainder_unique (a b q r : ℕ) (hr : r < b)
    (value : a = q*b+r) : q = a / b ∧ r = a % b := by
  have positive : 0 < b := by omega
  rw [value, Nat.add_comm]
  simp [Nat.add_mul_div_right, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, positive]

/-- This driver handles the two trivial division cases without scanning bits.
In the nontrivial case it starts with the quotient zero and the whole high
prefix as the reduced remainder. -/
def adaptiveDivMod (a b : ℕ) : ℕ × ℕ :=
  if b = 0 ∨ a < b then (0,a) else
    let j := bitLength (a : ℤ) - bitLength (b : ℤ) + 1
    restoreLowBits a b j (0,a / 2^j)

theorem adaptiveDivMod_correct (a b : ℕ) : adaptiveDivMod a b = (a / b,a % b) := by
  unfold adaptiveDivMod
  split
  next easy =>
    rcases easy with rfl | lt
    · simp
    · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
  next hard =>
    have positive : 0 < b := Nat.pos_of_ne_zero (fun z => hard (.inl z))
    have order : b ≤ a := Nat.le_of_not_gt (fun h => hard (.inr h))
    let j := bitLength (a : ℤ) - bitLength (b : ℤ) + 1
    let out := restoreLowBits a b j (0,a / 2^j)
    have initial : a / 2^j < b := (euclidean_division_column_width a b positive order).1
    have h : a = out.1*b+out.2 ∧ out.2 < b :=
      restoreLowBits_correct a b j 0 (a / 2^j) (by simp) initial
    obtain ⟨hq, hr⟩ := quotient_remainder_unique a b out.1 out.2 h.2 h.1
    exact Prod.ext hq hr

/-- One input pass plus a width-`wb+1` scan of only the columns that can
contribute a quotient bit. A physical implementation can multiply this
elementary budget by an instruction constant. -/
def adaptiveBudget (wa wb : ℕ) : ℕ :=
  wa + (wb+1)*(wa-wb+1)

theorem adaptiveBudget_le (wa wb : ℕ) (small : 1 ≤ wb) (order : wb ≤ wa) :
    adaptiveBudget wa wb ≤ 3*(wb*(wa-wb+1)) := by
  let t := wa-wb+1
  have ht : 1 ≤ t := by omega
  have eq : wa = wb+(t-1) := by omega
  have mul : wb*t = wb+wb*(t-1) := calc
    wb*t = wb*(1+(t-1)) := congrArg (fun u => wb*u) (by omega)
    _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  have wa_le : wa ≤ wb*t := by
    rw [eq,mul]
    have h := Nat.mul_le_mul_right (t-1) small
    simpa using Nat.add_le_add_left h wb
  have width : wb+1 ≤ 2*wb := by omega
  have rows := Nat.mul_le_mul_right t width
  change wa + (wb+1)*t ≤ 3*(wb*t)
  calc
    _ ≤ wb*t+2*(wb*t) := Nat.add_le_add wa_le
      (by simpa only [Nat.mul_assoc] using rows)
    _ = _ := by ring

theorem adaptiveEuclidBudget_le (a b : ℕ) (order : b ≤ a) :
    ((List.range (Euclid.divisions a b)).map fun i =>
      adaptiveBudget (bitLength (Euclid.r a b i)) (bitLength (Euclid.r a b (i+1)))).sum ≤
      18*bitLength a*bitLength b := by
  let f (i : ℕ) := adaptiveBudget (bitLength (Euclid.r a b i)) (bitLength (Euclid.r a b (i+1)))
  let g (i : ℕ) := bitLength (Euclid.r a b (i+1)) *
    (bitLength (Euclid.r a b i) - bitLength (Euclid.r a b (i+1)) + 1)
  have bound (i : ℕ) (hi : i ∈ List.range (Euclid.divisions a b)) : f i ≤ 3*g i := by
    have le := (successive_input_widths a b i order (List.mem_range.mp hi)).2
    have mono : bitLength (Euclid.r a b (i+1)) ≤ bitLength (Euclid.r a b i) := by
      unfold bitLength
      simpa only [Int.natAbs_natCast] using max_le_max (le_refl 1) (Nat.size_le_size le)
    exact adaptiveBudget_le _ _ (Nat.le_max_left _ _) mono
  have sum_le {l : List ℕ} (term : ∀ i ∈ l, f i ≤ 3*g i) :
      (l.map f).sum ≤ 3*(l.map g).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        exact Nat.add_le_add (term x (by simp)) (ih (fun i hi => term i (by simp [hi])))
  have sum := sum_le bound
  change ((List.range (Euclid.divisions a b)).map f).sum ≤ 3*euclidRestoringColumns a b at sum
  have h := Nat.mul_le_mul_left 3 (euclid_restoring_columns_le a b order)
  exact sum.trans (h.trans_eq (by ring))

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section

namespace ANT.Ch4.AdaptiveDivision
open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing

private theorem correction_concat {P : Program} {s u v : State} {t k : ℕ}
    (pre : run P s t = some u) (post : run P u k = some v) :
    run P s (t+k) = some v := by
  induction k generalizing v with
  | zero =>
      simp [run] at post
      subst v
      simpa using pre
  | succ k ih =>
      cases hr : run P u k with
      | none => simp [run, hr] at post
      | some mid =>
          have last : step P mid = some v := by simpa [run, hr] using post
          rw [Nat.add_succ, run, ih hr, Option.bind_some]
          exact last

private theorem digits_value_eq (m n : Memory) (a w : ℕ)
    (frame : ∀ j < w, n (a+j) = m (a+j)) :
    wordValue n a w = wordValue m a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
      rw [wordValue, wordValue, frame w (by omega)]
      rw [ih (fun i hi => frame i (by omega))]

private theorem digits_value_range (m : Memory) (a w : ℕ)
    (bits : ∀ j < w, m (a+j) = 0 ∨ m (a+j) = 1) :
    0 ≤ wordValue m a w ∧ wordValue m a w < 2^w := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
      obtain ⟨lower,upper⟩ := ih (fun j hj => bits j (by omega))
      rcases bits w (by omega) with h|h <;> simp [wordValue,h,pow_succ] <;> omega

/-- The actual compare/conditional-subtract suffix of a restoring column.
The protected width source is independent of the banks' allocated capacity.
The explicit reload makes the proof independent of the comparison's low-register
frame. The output bit and the conditional subtraction are on the same RAM run. -/
theorem correction_run (P : Program) (pc ar br widthSource bitReg a b w : ℕ) (m : Memory)
    (compareAt : Occurs P pc (compareWords ar br))
    (branchAt : P.getD (pc+11) .halt = .branch .lt (.direct ord) (.constant 0) (pc+32))
    (reloadAt : P.getD (pc+12) .halt =
      .arithmetic .add (.direct widthSource) (.constant 0) (.direct span))
    (subtractAt : Occurs P (pc+13) (combine true ar br ar))
    (oneAt : P.getD (pc+30) .halt = .arithmetic .add (.constant 1) (.constant 0) (.direct bitReg))
    (joinAt : P.getD (pc+31) .halt = .branch .eq (.constant 0) (.constant 0) (pc+33))
    (zeroAt : P.getD (pc+32) .halt = .arithmetic .add (.constant 0) (.constant 0) (.direct bitReg))
    (har : 32 ≤ ar) (hbr : 32 ≤ br) (hwidth : 32 ≤ widthSource) (hbit : bitReg < 32)
    (haa : ar < a) (hba : br < a) (hbb : 32 ≤ b) (apart : a+w ≤ b ∨ b+w ≤ a)
    (baseA : m ar = (a : ℤ)) (baseB : m br = (b : ℤ))
    (initialSpan : m span = (w : ℤ)) (storedWidth : m widthSource = (w : ℤ))
    (A : ∀ i < w, m (a+i) = 0 ∨ m (a+i) = 1)
    (B : ∀ i < w, m (b+i) = 0 ∨ m (b+i) = 1)
    (divisorPositive : 0 < wordValue m b w)
    (oneCorrection : wordValue m a w < 2 * wordValue m b w) :
    let small := wordValue m a w < wordValue m b w
    ∃ elapsed out, elapsed ≤ 10+24*w ∧ run P ⟨pc,m⟩ elapsed = some ⟨pc+33,out⟩ ∧
      out bitReg = (if small then 0 else 1) ∧
      wordValue out a w = (if small then wordValue m a w else wordValue m a w - wordValue m b w) ∧
      (0 ≤ wordValue out a w ∧ wordValue out a w < wordValue m b w) ∧
      (∀ i < w, out (a+i) = 0 ∨ out (a+i) = 1) ∧
      (∀ k, 32 ≤ k → (k < a ∨ a+w ≤ k) → out k = m k) := by
  dsimp only
  let X := wordValue m a w
  let D := wordValue m b w
  let ticks := 3+8*w+differingColumns m a b w
  obtain ⟨s,pcmp,sord,data,cmpCost⟩ :=
    compareWords_run P pc ar br a b w m compareAt har hbr (by omega) hbb baseA baseB initialSpan
  have hd := (highestDifference_spec m a b w A B).1
  change highestDifference m a b w < 0 ↔ X < D at hd
  have choose : step P ⟨pc+11,s⟩ =
      some ⟨if X < D then pc+32 else pc+12,s⟩ := by
    rw [step, branchAt]
    simp [ANTLocal.IntRAM.read, comparison, sord, hd]
  have pcmp' : run P ⟨pc,m⟩ ticks = some ⟨pc+11,s⟩ := pcmp
  have cmpCost' : ticks ≤ 3+9*w := cmpCost
  by_cases small : X < D
  · let out := Function.update s bitReg 0
    have reached : run P ⟨pc,m⟩ (ticks+1) = some ⟨pc+32,s⟩ := by
      rw [run,pcmp',Option.bind_some,choose,if_pos small]
    have write : step P ⟨pc+32,s⟩ = some ⟨pc+33,out⟩ := by
      rw [step,zeroAt]
      simp [ANTLocal.IntRAM.read, address,arithmetic,out]
    have r : run P ⟨pc,m⟩ (ticks+2) = some ⟨pc+33,out⟩ := by
      change run P ⟨pc,m⟩ ((ticks+1)+1) = _
      rw [run,reached,Option.bind_some,write]
    have allHigh : ∀ k, 32 ≤ k → out k = m k := by
      intro k hk
      simp [out,Function.update_of_ne (show k ≠ bitReg by omega),data k hk]
    have resultValue : wordValue out a w = X :=
      digits_value_eq m out a w (fun j _ => allHigh _ (by omega))
    have hob := (digits_value_range m a w A).1
    refine ⟨ticks+2,out,by omega,r,?_,?_,?_,?_,?_⟩
    · simp [out,show wordValue m a w < wordValue m b w from small]
    · rw [resultValue,if_pos small]
    · rw [resultValue]
      exact ⟨hob,small⟩
    · intro i hi; rw [allHigh _ (by omega)]
      exact A i hi
    · intro k hk _
      exact allHigh k hk
  · let u := Function.update s span (w : ℤ)
    have reached : run P ⟨pc,m⟩ (ticks+1) = some ⟨pc+12,s⟩ := by
      rw [run,pcmp',Option.bind_some,choose,if_neg small]
    have reload : step P ⟨pc+12,s⟩ = some ⟨pc+13,u⟩ := by
      rw [step,reloadAt]
      simp [ANTLocal.IntRAM.read, address,arithmetic,data widthSource hwidth,storedWidth,u]
    have r : run P ⟨pc,m⟩ (ticks+2) = some ⟨pc+13,u⟩ := by
      change run P ⟨pc,m⟩ ((ticks+1)+1) = _
      rw [run,reached,Option.bind_some,reload]
    have keep (k : ℕ) (hk : 32 ≤ k) : u k = m k := by
      simp [u,Function.update_of_ne (show k ≠ span by unfold span; omega),data k hk]
    have ua : ∀ i < w, u (a+i) = 0 ∨ u (a+i) = 1 := by
      intro i hi; rw [keep _ (by omega)]
      exact A i hi
    have ub : ∀ i < w, u (b+i) = 0 ∨ u (b+i) = 1 := by
      intro i hi; rw [keep _ (by omega)]
      exact B i hi
    have over : compatibleWords b a w := .inr (apart.symm)
    have uptrA := (keep ar har).trans baseA
    have uptrB := (keep br hbr).trans baseB
    obtain ⟨spent,v,_,cost,subtracted,hcarry,bin,frame,subValue⟩ :=
      combine_run true P (pc+13) ar br ar a b a w u subtractAt har hbr har haa hba haa
        (by omega) hbb uptrA uptrB uptrA (by simp [u]) (.inl rfl) over ua ub
    have higher (k : ℕ) (hk : 32 ≤ k) (outbank : k < a ∨ a+w ≤ k) : v k = m k := by
      have nw : ¬ combineWorkRegister k := by unfold combineWorkRegister lane ptr xDigit yDigit value carry; omega
      exact (frame k nw outbank).trans (keep k hk)
    have uA : wordValue u a w = X := digits_value_eq m u a w (fun i _ => keep _ (by omega))
    have uB : wordValue u b w = D := digits_value_eq m u b w (fun i _ => keep _ (by omega))
    have algebra : wordValue v a w - 2^w*v carry = X-D := by
      simpa only [if_true,uA,uB] using subValue
    have correct : wordValue v a w = X-D := by
      have upper := (digits_value_range v a w bin).2
      rcases hcarry with zero|one
      · simpa [zero] using algebra
      · rw [one,mul_one] at algebra
        omega
    have rest := correction_concat r subtracted
    have atEnd : run P ⟨pc,m⟩ ((ticks+2)+spent) = some ⟨pc+30,v⟩ := by
      convert rest using 2 <;> omega
    let out := Function.update v bitReg 1
    have one : step P ⟨pc+30,v⟩ = some ⟨pc+31,out⟩ := by
      rw [step,oneAt]
      simp [ANTLocal.IntRAM.read, address,arithmetic,out]
    have join : step P ⟨pc+31,out⟩ = some ⟨pc+33,out⟩ := by
      rw [step,joinAt]
      simp [ANTLocal.IntRAM.read, comparison]
    have yes : run P ⟨pc,m⟩ (((ticks+2)+spent)+1) = some ⟨pc+31,out⟩ := by
      rw [run,atEnd,Option.bind_some,one]
    have final : run P ⟨pc,m⟩ (((ticks+2)+spent)+1+1) = some ⟨pc+33,out⟩ := by
      rw [run,yes,Option.bind_some,join]
    have untouched (k : ℕ) (hk : 32 ≤ k) : out k = v k := by
      exact Function.update_of_ne (show k ≠ bitReg by omega) _ _
    have resultValue : wordValue out a w = X-D :=
      (digits_value_eq v out a w (fun i _ => untouched _ (by omega))).trans correct
    refine ⟨((ticks+2)+spent)+1+1,out,by omega,final,?_,?_,?_,?_,?_⟩
    · simp [out,show ¬wordValue m a w < wordValue m b w from small]
    · rw [resultValue,if_neg small]
    · rw [resultValue]
      change 0 ≤ X-D ∧ X-D < D
      change X < 2*D at oneCorrection
      omega
    · intro i hi
      rw [untouched _ (by omega)]
      exact bin i hi
    · intro k hk ho
      exact (untouched k hk).trans (higher k hk ho)

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section

namespace ANT.Ch4.AdaptiveDivision
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

private theorem fill_value {m out : Memory} {base w : ℕ} {bit : ℤ}
    (digits : ∀ i < w, out (base + i) = if i = 0 then bit else m (base + (i - 1))) :
    wordValue out base w + 2 ^ w * (if w = 0 then bit else m (base + (w - 1))) =
      2 * wordValue m base w + bit := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
    have prev := ih (fun i hi => digits i (by omega))
    have cur := digits w (by omega)
    simp only [Nat.add_one_sub_one, Nat.add_one_ne_zero, ite_false, wordValue, pow_succ]
    rw [cur]
    linear_combination prev

/-- A relocatable restoring column. Its active span comes from memory, so
this block can be reused for divisions by differently sized divisors. -/
def columnBlock (ar br widthSource bitSource bitReg : ℕ) : Block :=
  ⟨44, fun pc =>
    ((shiftOne ar (imm 0)).emit pc ++ (storeAt ar (reg bitSource)).emit (pc + 10)) ++
    (((compareWords ar br).emit (pc + 11) ++
      [.deterministic (.branch .lt (reg ord) (imm 0) (pc + 43))] ++
      (put span (reg widthSource)).emit (pc + 23)) ++
    ((combine true ar br ar).emit (pc + 24) ++ (put bitReg (imm 1)).emit (pc + 41) ++
      [jump (pc + 44)] ++ (put bitReg (imm 0)).emit (pc + 43)))⟩

private theorem getD_before {α : Type} (l r : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_after {α : Type} (l r : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    (l ++ r).getD i d = r.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

set_option maxHeartbeats 700000 in
/-- Run one restoring column at its active width. A protected input cell holds
its numerator bit. A zero-fill shift followed by an indirect store inserts
that bit while preserving the divisor and all other high cells. -/
theorem column_run (P : Program) (pc ar br widthSource bitSource bitReg a b w : ℕ)
    (m : Memory) (bit : ℤ)
    (loc : Occurs P pc (columnBlock ar br widthSource bitSource bitReg))
    (har : 32 ≤ ar) (hbr : 32 ≤ br) (hwidth : 32 ≤ widthSource) (hbitSource : 32 ≤ bitSource)
    (hbitReg : bitReg < 32) (haa : ar < a) (hba : br < a) (ha : 64 ≤ a) (hb : 32 ≤ b)
    (apart : a + w ≤ b ∨ b + w ≤ a)
    (widthOutside : widthSource < a ∨ a + w ≤ widthSource)
    (inputOutside : bitSource < a ∨ a + w ≤ bitSource)
    (baseA : m ar = (a : ℤ)) (baseB : m br = (b : ℤ))
    (initialSpan : m span = (w : ℤ)) (storedWidth : m widthSource = (w : ℤ))
    (storedBit : m bitSource = bit) (binary : bit = 0 ∨ bit = 1)
    (A : ∀ i < w, m (a + i) = 0 ∨ m (a + i) = 1)
    (B : ∀ i < w, m (b + i) = 0 ∨ m (b + i) = 1)
    (divisorPositive : 0 < wordValue m b w)
    (remainderSmall : wordValue m a w < wordValue m b w)
    (spareBit : 2 * wordValue m b w ≤ 2 ^ w) :
    let X := 2 * wordValue m a w + bit
    let D := wordValue m b w
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 44,out⟩ (14 + 32 * w) ∧
      out bitReg = (if X < D then 0 else 1) ∧
      wordValue out a w = (if X < D then X else X - D) ∧
      (0 ≤ wordValue out a w ∧ wordValue out a w < D) ∧
      (∀ i < w, out (a + i) = 0 ∨ out (a + i) = 1) ∧
      (∀ k, 32 ≤ k → (k < a ∨ a + w ≤ k) → out k = m k) := by
  dsimp only
  have fetch (i : Fin 44) := loc i
  let shiftCode := deterministicCode ((shiftOne ar (imm 0)).emit pc)
  let compareCode := deterministicCode ((compareWords ar br).emit (pc + 11))
  let subCode := deterministicCode ((combine true ar br ar).emit (pc + 24))
  let shiftStore : Program := shiftCode ++
    [.arithmetic .add (.direct bitSource) (.constant 0) (.indirect ar)]
  let compareBranch : Program := compareCode ++
    [.branch .lt (.direct ord) (.constant 0) (pc + 43),
      .arithmetic .add (.direct widthSource) (.constant 0) (.direct span)]
  let subFinish : Program := subCode ++
    [.arithmetic .add (.constant 1) (.constant 0) (.direct bitReg),
      .branch .eq (.constant 0) (.constant 0) (pc + 44),
      .arithmetic .add (.constant 0) (.constant 0) (.direct bitReg)]
  have assemble : deterministicCode ((columnBlock ar br widthSource bitSource bitReg).emit pc) =
      shiftStore ++ (compareBranch ++ subFinish) := by
    simp only [columnBlock, deterministicCode, List.map_append]
    rfl
  have hsSize : shiftCode.length = 10 := rfl
  have hcSize : compareCode.length = 11 := rfl
  have hdSize : subCode.length = 17 := rfl
  have hssSize : shiftStore.length = 11 := rfl
  have hcsSize : compareBranch.length = 13 := rfl
  have shiftAt : Occurs P pc (shiftOne ar (imm 0)) := by
    intro i
    change Fin 10 at i
    have h := fetch (show Fin 44 from ⟨i.val, by omega⟩)
    change P.getD (pc + i.val) .halt = _ at h
    change _ = (deterministicCode ((columnBlock ar br widthSource bitSource bitReg).emit pc)).getD
      i.val .halt at h
    rw [assemble, getD_before _ _ _ _ (by rw [hssSize]; omega),
      show shiftStore = shiftCode ++ _ from rfl,
      getD_before _ _ _ _ (by rw [hsSize]; exact i.isLt)] at h
    exact h
  have inputAt : P.getD (pc + 10) .halt =
      .arithmetic .add (.direct bitSource) (.constant 0) (.indirect ar) := by
    exact fetch ⟨10, by decide⟩
  have compareAt : Occurs P (pc + 11) (compareWords ar br) := by
    intro i
    change Fin 11 at i
    have h := fetch (show Fin 44 from ⟨11 + i.val, by omega⟩)
    change _ = (deterministicCode ((columnBlock ar br widthSource bitSource bitReg).emit pc)).getD
      (11 + i.val) .halt at h
    rw [assemble, getD_after _ _ _ _ (by rw [hssSize]; omega), hssSize,
      Nat.add_sub_cancel_left, getD_before _ _ _ _ (by rw [hcsSize]; omega),
      show compareBranch = compareCode ++ _ from rfl,
      getD_before _ _ _ _ (by rw [hcSize]; exact i.isLt)] at h
    simpa only [Nat.add_assoc] using h
  have branchAt : P.getD (pc + 11 + 11) .halt =
      .branch .lt (.direct ord) (.constant 0) (pc + 11 + 32) := by
    exact fetch ⟨22, by decide⟩
  have reloadAt : P.getD (pc + 11 + 12) .halt =
      .arithmetic .add (.direct widthSource) (.constant 0) (.direct span) := by
    exact fetch ⟨23, by decide⟩
  have subtractAt : Occurs P (pc + 11 + 13) (combine true ar br ar) := by
    intro i
    change Fin 17 at i
    have h := fetch (show Fin 44 from ⟨24 + i.val, by omega⟩)
    change _ = (deterministicCode ((columnBlock ar br widthSource bitSource bitReg).emit pc)).getD
      (24 + i.val) .halt at h
    rw [assemble, getD_after _ _ _ _ (by rw [hssSize]; omega), hssSize,
      getD_after _ _ _ _ (by rw [hcsSize]; omega), hcsSize,
      show 24 + i.val - 11 - 13 = i.val by omega,
      show subFinish = subCode ++ _ from rfl,
      getD_before _ _ _ _ (by rw [hdSize]; exact i.isLt)] at h
    have addresses : pc + 11 + 13 = pc + 24 := by omega
    change P.getD (pc + 11 + 13 + i.val) .halt =
      (deterministicCode ((combine true ar br ar).emit (pc + 11 + 13))).getD i.val .halt
    rw [addresses]
    simpa only [Nat.add_assoc] using h
  have oneAt : P.getD (pc + 11 + 30) .halt =
      .arithmetic .add (.constant 1) (.constant 0) (.direct bitReg) := by
    exact fetch ⟨41, by decide⟩
  have joinAt : P.getD (pc + 11 + 31) .halt =
      .branch .eq (.constant 0) (.constant 0) (pc + 11 + 33) := by
    exact fetch ⟨42, by decide⟩
  have zeroAt : P.getD (pc + 11 + 32) .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.direct bitReg) := by
    exact fetch ⟨43, by decide⟩
  have hw : 0 < w := by
    by_contra! h
    have eq : w = 0 := Nat.eq_zero_of_le_zero h
    simp [eq, wordValue] at divisorPositive
  obtain ⟨s, shift, frame, shifted⟩ := shift_zero_run P pc ar a w m shiftAt har haa ha baseA initialSpan
  have high (k : ℕ) (hk : 32 ≤ k) (outside : k < a ∨ a + w ≤ k) : s k = m k := by
    apply frame k _ _ _ _ outside <;> simp only [ptr, xDigit, lane, carry] <;> omega
  have ptrA : s ar = (a : ℤ) := (high ar har (.inl haa)).trans baseA
  have saved : s bitSource = bit := (high bitSource hbitSource inputOutside).trans storedBit
  let n := Function.update s a bit
  have insert : Path P ⟨pc + 10,s⟩ ⟨pc + 11,n⟩ 1 := by
    apply path1
    rw [step, inputAt]
    simp [ANTLocal.IntRAM.read, address, arithmetic, ptrA, saved, n]
  have beforeCorrect (k : ℕ) (hk : 32 ≤ k) (out : k < a ∨ a + w ≤ k) : n k = m k := by
    have ne : k ≠ a := by omega
    simpa [n, Function.update_of_ne ne] using high k hk out
  have spanOK : n span = (w : ℤ) := by
    have sspan : s span = m span := frame _ (by decide) (by decide) (by decide) (by decide)
      (.inl (by change 5 < a; omega))
    simp [n, Function.update_of_ne (show span ≠ a by change 5 ≠ a; omega), sspan, initialSpan]
  have repr (i : ℕ) (hi : i < w) : n (a + i) = if i = 0 then bit else m (a + (i - 1)) := by
    by_cases hz : i = 0
    · subst i
      simp [n]
    · simp [n, Function.update_of_ne (show a + i ≠ a by omega), shifted i hi, hz]
  have abin : ∀ i < w, n (a + i) = 0 ∨ n (a + i) = 1 := by
    intro i hi
    rw [repr i hi]
    split
    · exact binary
    · exact A _ (by omega)
  have bFrame (i : ℕ) (hi : i < w) : n (b + i) = m (b + i) := by
    apply beforeCorrect _ (by omega)
    rcases apart with left | right
    · exact .inr (by omega)
    · exact .inl (by omega)
  have bbin : ∀ i < w, n (b + i) = 0 ∨ n (b + i) = 1 := by
    intro i hi
    rw [bFrame i hi]
    exact B i hi
  have divVal : wordValue n b w = wordValue m b w := digits_value_eq m n b w bFrame
  have twoRemainders : 2 * wordValue m a w + bit < 2 * wordValue m b w := by
    rcases binary with zero | one
    · rw [zero]
      omega
    · rw [one]
      omega
  have full := fill_value repr
  rw [if_neg (by omega : w ≠ 0)] at full
  have outputRange := (digits_value_range n a w abin).1
  have shiftVal : wordValue n a w = 2 * wordValue m a w + bit := by
    have top := A (w - 1) (by omega)
    rcases top with zero | one
    · simpa [zero] using full
    · rw [one, mul_one] at full
      omega
  obtain ⟨t,out,cost,correct,q,r,rRange,digits,rest⟩ := correction_run P (pc + 11)
    ar br widthSource bitReg a b w n compareAt branchAt reloadAt subtractAt oneAt joinAt zeroAt
    har hbr hwidth hbitReg haa hba hb apart ((beforeCorrect ar har (.inl haa)).trans baseA)
    ((beforeCorrect br hbr (.inl hba)).trans baseB) spanOK
    ((beforeCorrect widthSource hwidth widthOutside).trans storedWidth) abin bbin
    (divVal.symm ▸ divisorPositive) (by simpa only [shiftVal, divVal] using twoRemainders)
  have finish : Path P ⟨pc + 11,n⟩ ⟨pc + 44,out⟩ (10 + 24 * w) :=
    ⟨t,cost, by simpa only [Nat.add_assoc] using correct⟩
  refine ⟨out, bound_mono (path_trans (path_trans shift insert) finish) (by omega), ?_, ?_, ?_,
    digits, ?_⟩
  · simpa only [shiftVal, divVal] using q
  · simpa only [shiftVal, divVal] using r
  · simpa only [divVal] using rRange
  · intro k hk outside
    exact (rest k hk outside).trans (beforeCorrect k hk outside)

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section

namespace ANT.Ch4.AdaptiveDivision
open ANTLocal ANTLocal.IntRAM

/-- A spare high digit suffices to hold the doubled restoring remainder before
possible subtraction. The bound is independent of the reserved bank capacity. -/
theorem divisor_fits_column (b : ℕ) : 2 * (b : ℤ) ≤ 2 ^ (bitLength b + 1) := by
  have size_le : b.size ≤ bitLength b := by
    unfold bitLength
    simpa only [Int.natAbs_natCast] using Nat.le_max_right 1 b.size
  have hb : b ≤ 2 ^ bitLength b := (Nat.lt_size_self b).le.trans
    (Nat.pow_le_pow_right (by decide) size_le)
  have h : 2 * b ≤ 2 ^ (bitLength b + 1) := by
    rw [pow_succ, Nat.mul_comm (2 ^ bitLength b) 2]
    exact Nat.mul_le_mul_left 2 hb
  exact_mod_cast h

/-- Summing the actual column instruction bounds with one spare digit yields a
quadratic bound in the two input lengths. This sum excludes loop control,
initialization, and input/output that still need to be connected to execution. -/
theorem adaptiveColumnClock_le (a b : ℕ) (order : b ≤ a) :
    ((List.range (Euclid.divisions a b)).map fun i =>
      (14 + 32 * (bitLength (Euclid.r a b (i + 1)) + 1)) *
        (bitLength (Euclid.r a b i) - bitLength (Euclid.r a b (i + 1)) + 1)).sum ≤
      468 * bitLength a * bitLength b := by
  let k (i : ℕ) := bitLength (Euclid.r a b (i + 1))
  let t (i : ℕ) := bitLength (Euclid.r a b i) - k i + 1
  let f (i : ℕ) := (14 + 32 * (k i + 1)) * t i
  let g (i : ℕ) := k i * t i
  have each (i : ℕ) : f i ≤ 78 * g i := by
    have width : 1 ≤ k i := Nat.le_max_left _ _
    have bound : 14 + 32 * (k i + 1) ≤ 78 * k i := by omega
    simpa only [f, g, Nat.mul_assoc] using Nat.mul_le_mul_right (t i) bound
  have sum_le (l : List ℕ) : (l.map f).sum ≤ 78 * (l.map g).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add (each x) ih
  have total := sum_le (List.range (Euclid.divisions a b))
  change ((List.range (Euclid.divisions a b)).map f).sum ≤ 78 * euclidRestoringColumns a b at total
  have budget := Nat.mul_le_mul_left 78 (euclid_restoring_columns_le a b order)
  exact total.trans (budget.trans_eq (by ring))

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

/-- Every prefix of the witnessing execution respects the word-size envelope. -/
def BoundedMemory (m : Memory) (B : ℕ) : Prop := ∀ k, (m k).natAbs ≤ B

def BoundedPath (P : Program) (s z : State) (ticks B : ℕ) : Prop :=
  ∃ fuel ≤ ticks, run P s fuel = some z ∧
    ∀ elapsed ≤ fuel, ∀ state, run P s elapsed = some state → BoundedMemory state.memory B

theorem BoundedMemory.write {m : Memory} {B i : ℕ} {v : ℤ}
    (h : BoundedMemory m B) (small : v.natAbs ≤ B) :
    BoundedMemory (Function.update m i v) B := by
  intro k
  by_cases eq : k=i
  · subst k; simpa only [Function.update_self] using small
  · simpa only [Function.update_of_ne eq] using h k

theorem BoundedPath.path {P s z ticks B} (h : BoundedPath P s z ticks B) : Path P s z ticks := by
  obtain ⟨f,hf,run,_⟩ := h
  exact ⟨f,hf,run⟩

theorem BoundedPath.output {P s z ticks B} (h : BoundedPath P s z ticks B) :
    BoundedMemory z.memory B := by
  obtain ⟨f,_,run,safe⟩ := h
  exact safe f le_rfl z run

theorem BoundedPath.widen {P s z ticks B} (h : BoundedPath P s z ticks B) {t : ℕ} (ht : ticks ≤ t) :
    BoundedPath P s z t B := by
  obtain ⟨f,hf,r,safe⟩ := h
  exact ⟨f,hf.trans ht,r,safe⟩

theorem BoundedPath.single {P s z B} (h : Path P s z 1)
    (first : BoundedMemory s.memory B) (last : BoundedMemory z.memory B) :
    BoundedPath P s z 1 B := by
  obtain ⟨f,hf,r⟩ := h
  refine ⟨f,hf,r,?_⟩
  intro t ht st rr
  by_cases h0 : t=0
  · subst t
    change some s = some st at rr
    obtain rfl := Option.some.inj rr
    exact first
  · have eq : t=f := by omega
    subst t
    rw [r] at rr
    obtain rfl := Option.some.inj rr
    exact last

theorem BoundedPath.trans {P s v z a b B} (first : BoundedPath P s v a B)
    (last : BoundedPath P v z b B) : BoundedPath P s z (a+b) B := by
  obtain ⟨i,hi,r,hs⟩ := first
  obtain ⟨j,hj,t,ht⟩ := last
  have app (k : ℕ) : run P s (i+k) = run P v k := by
    induction k with
    | zero => exact r
    | succ k ih => simp [run,ih]
  refine ⟨i+j, Nat.add_le_add hi hj, (app j).trans t, ?_⟩
  intro u hu st rr
  by_cases early : u ≤ i
  · exact hs u early st rr
  · have eq : i+(u-i)=u := by omega
    rw [← eq,app] at rr
    exact ht (u-i) (by omega) st rr

/-- The physical forward copy, also used to bring the staged tape down to the output prefix. -/
theorem traceCopy_run (P : Program) (pc source target n : ℕ) (data : ℕ → ℤ) (m : Memory)
    (copyOp : ∀ j < 5, P.getD (pc+j) .halt =
      ([.branch .eq (.direct 0) (.direct 2) (pc+5),
        .arithmetic .add (.indirect 0) (.constant 0) (.indirect 1),
        .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
        .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
        .branch .eq (.constant 0) (.constant 0) pc] : Program).getD j .halt)
    (lowSource : 3 ≤ source) (lowTarget : 3 ≤ target)
    (separate : target < source ∨ source + n ≤ target)
    (src : m 0 = (source : ℤ)) (dst : m 1 = (target : ℤ))
    (endPtr : m 2 = ((source + n : ℕ) : ℤ))
    (word : ∀ j < n, m (source+j) = data j)
    (B : ℕ) (safe : BoundedMemory m B) (srcBound : source+n ≤ B) (dstBound : target+n ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 5,out⟩ (1 + 5*n) B ∧
      out 1 = ((target+n : ℕ):ℤ) ∧
      (∀ j < n, out (target+j) = data j) ∧
      (∀ k, 2 ≤ k → (k<target ∨ target+n ≤ k) → out k = m k) := by
  have f0 : P.getD pc .halt = .branch .eq (.direct 0) (.direct 2) (pc+5) :=
    (copyOp 0 (by decide))
  have f1 : P.getD (pc+1) .halt = .arithmetic .add (.indirect 0) (.constant 0) (.indirect 1) :=
    copyOp 1 (by decide)
  have f2 : P.getD (pc+2) .halt = .arithmetic .add (.direct 0) (.constant 1) (.direct 0) :=
    copyOp 2 (by decide)
  have f3 : P.getD (pc+3) .halt = .arithmetic .add (.direct 1) (.constant 1) (.direct 1) :=
    copyOp 3 (by decide)
  have f4 : P.getD (pc+4) .halt = .branch .eq (.constant 0) (.constant 0) pc :=
    copyOp 4 (by decide)
  have go (remaining j : ℕ) (left : j+remaining=n) (s : Memory)
      (inPtr : s 0=((source+j:ℕ):ℤ)) (outPtr : s 1=((target+j:ℕ):ℤ))
      (close : s 2=((source+n:ℕ):ℤ)) (done : ∀ k<j, s (target+k)=data k)
      (live : ∀ k<n, j ≤ k → s (source+k)=data k) (sb : BoundedMemory s B) :
      ∃ out, BoundedPath P ⟨pc,s⟩ ⟨pc+5,out⟩ (1+5*remaining) B ∧
        out 1=((target+n:ℕ):ℤ) ∧ (∀ k<n, out (target+k)=data k) ∧
        (∀ k, 2 ≤ k → (k<target ∨ target+n ≤ k) → out k=s k) := by
    induction remaining generalizing s j with
    | zero =>
      have same : j=n := by omega
      have stop : Path P ⟨pc,s⟩ ⟨pc+5,s⟩ 1 := by
        apply path1
        rw [step,f0]
        simp [ANTLocal.IntRAM.read,comparison,inPtr,close,same]
      exact ⟨s,by simpa using (BoundedPath.single stop sb sb),by simpa only [same] using outPtr,
        fun k hk => done k (by omega),fun _ _ _ => rfl⟩
    | succ r ih =>
      let t := Function.update s (target+j) (data j)
      let v := Function.update t 0 ((source+j+1:ℕ):ℤ)
      let q := Function.update v 1 ((target+j+1:ℕ):ℤ)
      have fresh : j<n := by omega
      have start : Path P ⟨pc,s⟩ ⟨pc+1,s⟩ 1 := by
        apply path1
        rw [step,f0]
        simp [ANTLocal.IntRAM.read,comparison,inPtr,close]
        omega
      have copy : Path P ⟨pc+1,s⟩ ⟨pc+2,t⟩ 1 := by
        have payload : ANTLocal.IntRAM.read s (.indirect 0) = some (data j) := by
          rw [ANTLocal.IntRAM.read,inPtr,if_pos (Int.natCast_nonneg _),Int.toNat_natCast,
            live _ fresh le_rfl]
        have targetAt : address s (.indirect 1) = some (target+j) := by
          rw [address,outPtr,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
        apply path1
        rw [step,f1]
        simp only [payload,targetAt]
        simp [ANTLocal.IntRAM.read,arithmetic,t]
      have stepA : Path P ⟨pc+2,t⟩ ⟨pc+3,v⟩ 1 := by
        have t0 : t 0=((source+j:ℕ):ℤ) :=
          (Function.update_of_ne (by omega : 0 ≠ target+j) _ _).trans inPtr
        apply path1
        rw [step,f2]
        simp [ANTLocal.IntRAM.read,address,arithmetic,t0,v]
      have stepB : Path P ⟨pc+3,v⟩ ⟨pc+4,q⟩ 1 := by
        have v1 : v 1=((target+j:ℕ):ℤ) :=
          (Function.update_of_ne (by decide : (1:ℕ) ≠ 0) _ _).trans
            ((Function.update_of_ne (by omega : 1 ≠ target+j) _ _).trans outPtr)
        apply path1
        rw [step,f3]
        simp [ANTLocal.IntRAM.read,address,arithmetic,v1,q]
      have again : Path P ⟨pc+4,q⟩ ⟨pc,q⟩ 1 := by
        apply path1
        rw [step,f4]
        simp [ANTLocal.IntRAM.read,comparison]
      have kept (k : ℕ) (above : 2 ≤ k) (ne : k ≠ target+j) : q k=s k := by
        simp only [q,v,t,Function.update_of_ne (show k ≠ 0 by omega),
          Function.update_of_ne (show k ≠ 1 by omega),Function.update_of_ne ne]
      have end' : q 2=((source+n:ℕ):ℤ) :=
        (kept _ (by decide) (by omega)).trans close
      have newDone (k : ℕ) (hk : k<j+1) : q (target+k)=data k := by
        by_cases eq : k=j
        · simp [eq,q,v,t,Function.update_of_ne (show target+j ≠ 0 by omega),
            Function.update_of_ne (show target+j ≠ 1 by omega)]
        · exact (kept _ (by omega) (by omega)).trans (done k (by omega))
      have newLive (k : ℕ) (hk : k<n) (le : j+1 ≤ k) : q (source+k)=data k := by
        exact (kept _ (by omega) (by rcases separate with h|h <;> omega)).trans (live k hk (by omega))
      have tb : BoundedMemory t B := sb.write (by rw [← live j fresh le_rfl]; exact sb _)
      have vb : BoundedMemory v B := tb.write (by simpa only [Int.natAbs_natCast] using
        (show source+j+1 ≤ B by omega))
      have qb : BoundedMemory q B := vb.write (by simpa only [Int.natAbs_natCast] using
        (show target+j+1 ≤ B by omega))
      obtain ⟨out,finish,ending,digits,fr⟩ := ih (j+1) (by omega) q
        (by simp [q,v,add_assoc]) (by simp [q,add_assoc]) end' newDone newLive qb
      have head := ((((BoundedPath.single start sb sb).trans (BoundedPath.single copy sb tb)).trans
        (BoundedPath.single stepA tb vb)).trans (BoundedPath.single stepB vb qb)).trans
        (BoundedPath.single again qb qb)
      exact ⟨out,(head.trans finish).widen (by omega),ending,digits,
        fun k hk h => (fr k hk h).trans (kept k hk (by omega))⟩
  exact go n 0 (by omega) m (by simpa using src) (by simpa using dst) endPtr
    (by omega) (fun k hk _ => word k hk) safe

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal ANTLocal.IntRAM
private theorem euclidGetBefore {A : Type} (a b : List A) (i : ℕ) (defaultValue : A)
    (h : i < a.length) : (a++b).getD i defaultValue=a.getD i defaultValue := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem euclidGetAfter {A : Type} (a b : List A) (i : ℕ) (defaultValue : A)
    (h : a.length ≤ i) : (a++b).getD i defaultValue=b.getD (i-a.length) defaultValue := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

abbrev EuclidInput (a b : ℕ) : List ℤ := [(a:ℤ),(b:ℤ)]

def CellLimit (P : Program) (s : State) (fuel bound : ℕ) : Prop :=
  ∀ elapsed ≤ fuel, ∀ t, run P s elapsed = some t → ∀ j, (t.memory j).natAbs ≤ bound

theorem euclid_run_add (P : Program) (s : State) (a b : ℕ) :
    run P s (a+b) = (run P s a).bind (fun t => run P t b) := by
  induction b with
  | zero => cases run P s a <;> rfl
  | succ b ih => rw [Nat.add_succ,run,ih]; simp [run,Option.bind_assoc]

theorem nextEuclid {P : Program} {i s t : State} {n : ℕ}
    (hs : run P i n=some s) (ht : step P s=some t) :
    run P i (n+1)=some t := by
  rw [run,hs]; exact ht

theorem cellLimit_append {P : Program} {s t : State} {n k bound : ℕ}
    (arrive : run P s n=some t) (head : CellLimit P s n bound) (tail : CellLimit P t k bound) :
    CellLimit P s (n+k) bound := by
  intro e he u run_u j
  by_cases early : e≤n
  · exact head _ early u run_u j
  · rw [show e=n+(e-n) by omega,euclid_run_add,arrive] at run_u
    exact tail _ (by omega) u run_u j

theorem list_update_limit {m : Memory} {i B : ℕ} {v : ℤ}
    (h : ∀ j, (m j).natAbs≤B) (fit : v.natAbs≤B) :
    ∀ j, ((Function.update m i v) j).natAbs≤B := by
  intro j
  by_cases e : j=i
  · subst j; simpa using fit
  · simpa [Function.update_of_ne e] using h j

def euclidRelocate (base : ℕ) : Instruction → Instruction
  | .branch op a b dest => .branch op a b (base+dest)
  | i => i

def euclidPlace (base : ℕ) (s : State) : State := ⟨base+s.pc,s.memory⟩

def euclidGuard (trace : Bool) : Program :=
  [.arithmetic .add (.direct 2) (.constant 4) (.direct 0),
   .branch .ne (.indirect 0) (.constant 1) 6,
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .branch .ne (.indirect 0) (.constant 0) 6,
   .arithmetic .add (.constant (if trace then 2 else 1)) (.constant 0) (.direct 0), .halt,
   .arithmetic .add (.constant 2) (.constant 0) (.direct 0)]

def guardedEuclid (trace : Bool) (body : Program) : Program :=
  euclidGuard trace ++ body.map (euclidRelocate 7)

theorem guarded_fetch (trace : Bool) (body : Program) (pc : ℕ) :
    (guardedEuclid trace body).getD (7+pc) .halt =
      euclidRelocate 7 (body.getD pc .halt) := by
  rw [guardedEuclid,euclidGetAfter _ _ _ _ (by change 7≤7+pc;omega)]
  change (body.map (euclidRelocate 7)).getD (7+pc-7) .halt = _
  rw [Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases body[pc]? <;> rfl

theorem euclid_step_placed (trace : Bool) (body : Program) (s : State) :
    step (guardedEuclid trace body) (euclidPlace 7 s) = (step body s).map (euclidPlace 7) := by
  rw [step,step]
  change (match (guardedEuclid trace body).getD (7+s.pc) .halt with
    | .halt => _
    | .arithmetic _ _ _ _ => _
    | .branch _ _ _ _ => _)=_
  rw [guarded_fetch]
  cases h : body.getD s.pc .halt with
  | halt => rfl
  | arithmetic op a b dest =>
    simp only [euclidRelocate,euclidPlace]
    cases ha : read s.memory a <;> simp [ha]
    case some x =>
      cases hb : read s.memory b <;> simp [hb]
      case some y =>
        cases hv : arithmetic op x y <;> simp [hv]
        case some v => cases hd : address s.memory dest <;> simp [euclidPlace, Nat.add_assoc]
  | branch op a b dest =>
    simp only [euclidRelocate,euclidPlace]
    cases ha : read s.memory a <;> simp [ha]
    case some x =>
      cases hb : read s.memory b <;> simp [hb]
      case some y =>
        cases c : comparison op x y <;> simp [euclidPlace,Nat.add_assoc]

theorem euclid_run_placed (trace : Bool) (body : Program) (s : State) (fuel : ℕ) :
    run (guardedEuclid trace body) (euclidPlace 7 s) fuel =
      (run body s fuel).map (euclidPlace 7) := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih]
    cases run body s n <;> simp [euclid_step_placed]

theorem euclid_placed_cap (trace : Bool) (body : Program) (s : State) (fuel B : ℕ)
    (h : CellLimit body s fuel B) :
    CellLimit (guardedEuclid trace body) (euclidPlace 7 s) fuel B := by
  intro e he t path j
  rw [euclid_run_placed] at path
  cases eq : run body s e with
  | none => simp [eq] at path
  | some q =>
    have same := Option.some.inj (by simpa only [eq,Option.map_some] using path :
      some (euclidPlace 7 q) = some t)
    rw [← same]
    exact h e he q eq j

theorem euclidInput_repr (a b : ℕ) :
    serialize (EuclidInput a b) = [2,0,((binaryDigits a).length:ℤ)] ++
      (binaryDigits a).map Int.ofNat ++ [0,((binaryDigits b).length:ℤ)] ++
      (binaryDigits b).map Int.ofNat := by
  simp [serialize,serializeInteger,List.append_assoc]

theorem euclidInput_len (a b : ℕ) :
    (serialize (EuclidInput a b)).length =
      (binaryDigits a).length+(binaryDigits b).length+5 := by
  rw [euclidInput_repr]
  simp
  omega

theorem euclid_input_cap (a b : ℕ) (j : ℕ) :
    ((inputMemory (EuclidInput a b)) j).natAbs ≤ (serialize (EuclidInput a b)).length+1 := by
  let xs := serialize (EuclidInput a b)
  have digitBound (x : ℕ) (u : ℕ) (h : u ∈ binaryDigits x) : u<2 := by
    by_cases x0 : x=0
    · subst x
      simp [binaryDigits] at h
      omega
    · exact Nat.digits_lt_base (by decide) (by simpa [binaryDigits,x0] using h)
  have member : ∀ u ∈ xs, (u:ℤ).natAbs ≤ xs.length+1 := by
    intro u hu
    unfold xs at hu ⊢
    rw [euclidInput_len,euclidInput_repr] at *
    simp only [List.mem_append] at hu
    rcases hu with ((h|h)|h)|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> simp <;> omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have := digitBound a v hv
      simp
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp <;> omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have := digitBound b v hv
      simp
      omega
  change (xs.getD j 0).natAbs ≤ xs.length+1
  by_cases jj : j<xs.length
  · rw [← List.getElem_eq_getD (h:=jj)]
    exact member _ (List.getElem_mem jj)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : xs.length≤j)]

theorem euclidInput_metadata (a b : ℕ) :
    let m := inputMemory (EuclidInput a b)
    let al := (binaryDigits a).length
    let bl := (binaryDigits b).length
    m 0=2 ∧ m 2=(al:ℤ) ∧ m (al+4)=(bl:ℤ) ∧
      m (al+5)=(((binaryDigits b).getD 0 0 : ℕ):ℤ) := by
  dsimp only
  let al := (binaryDigits a).length
  let bl := (binaryDigits b).length
  change inputMemory (EuclidInput a b) 0=2 ∧
    inputMemory (EuclidInput a b) 2=(al:ℤ) ∧
    inputMemory (EuclidInput a b) (al+4)=(bl:ℤ) ∧ _
  change ((serialize (EuclidInput a b)).getD 0 0=2) ∧
    ((serialize (EuclidInput a b)).getD 2 0=(al:ℤ)) ∧
    ((serialize (EuclidInput a b)).getD (al+4) 0=(bl:ℤ)) ∧
    (serialize (EuclidInput a b)).getD (al+5) 0=_
  rw [euclidInput_repr]
  let aa : List ℤ := [2,0,(al:ℤ)] ++ (binaryDigits a).map Int.ofNat
  let pre := aa ++ [0,(bl:ℤ)]
  have la : aa.length=al+3 := by simp [aa,al]
  have lp : pre.length=al+5 := by simp [pre,la]
  change (pre ++ (binaryDigits b).map Int.ofNat).getD 0 0=2 ∧
    (pre ++ (binaryDigits b).map Int.ofNat).getD 2 0=(al:ℤ) ∧
    (pre ++ (binaryDigits b).map Int.ofNat).getD (al+4) 0=(bl:ℤ) ∧
    (pre ++ (binaryDigits b).map Int.ofNat).getD (al+5) 0=_
  refine ⟨rfl,rfl,?_,?_⟩
  · have hp : al+4<pre.length := by rw [lp]; omega
    rw [euclidGetBefore _ _ _ _ hp]
    change (aa ++ [0,(bl:ℤ)]).getD (al+4) 0=(bl:ℤ)
    rw [euclidGetAfter _ _ _ _ (by omega),show al+4-aa.length=1 by omega]
    rfl
  · rw [euclidGetAfter _ _ _ _ (by omega),lp,Nat.sub_self]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases (binaryDigits b)[0]? <;> rfl

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision
open ANTLocal ANTLocal.IntRAM

private theorem guard_single_cap (P : Program) (s t : State) (B : ℕ)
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

theorem euclid_zero_encoding (b : ℕ) :
    ((binaryDigits b).length=1 ∧ (binaryDigits b).getD 0 0=0) ↔ b=0 := by
  have represented : Nat.ofDigits 2 (binaryDigits b)=b := by
    by_cases z : b=0
    · subst b; decide
    · rw [binaryDigits,if_neg z,Nat.ofDigits_digits]
  constructor
  · rintro ⟨length,first⟩
    obtain ⟨digit,eq⟩ := List.length_eq_one_iff.mp length
    rw [eq] at first represented
    change digit=0 at first
    subst digit
    exact represented.symm
  · rintro rfl
    decide

def euclidZeroOutput (trace : Bool) (a : ℕ) : List ℤ :=
  if trace then [(a:ℤ),0] else [(a:ℤ)]

private theorem guard_output (trace : Bool) (a : ℕ) :
    outputMatches (Function.update (inputMemory (EuclidInput a 0)) 0
      (if trace then 2 else 1)) (euclidZeroOutput trace a) := by
  intro j inside
  cases trace with
  | false =>
    let firstEncoding := serializeInteger (a:ℤ)
    have src : serialize (EuclidInput a 0) = 2 :: (firstEncoding ++ serializeInteger 0) := by
      simp [EuclidInput,serialize,firstEncoding]
    have out : serialize (euclidZeroOutput false a) = 1 :: firstEncoding := by
      simp [euclidZeroOutput,serialize,firstEncoding]
    rw [out] at inside ⊢
    cases j with
    | zero => simp
    | succ j =>
      have hj : j<firstEncoding.length := by simpa using inside
      simp only [Bool.false_eq_true,if_false,Function.update_of_ne (by omega : j+1≠0), inputMemory,src,
        List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem?_append_left hj]
  | true =>
    have mzero := (euclidInput_metadata a 0).1
    rw [show euclidZeroOutput true a=EuclidInput a 0 from rfl]
    change (Function.update (inputMemory (EuclidInput a 0)) 0 2) j=_
    have eq : Function.update (inputMemory (EuclidInput a 0)) 0 2 =
        inputMemory (EuclidInput a 0) := by nth_rw 1 [← mzero]; exact Function.update_eq_self _ _
    rw [eq]
    rfl

set_option maxHeartbeats 1200000 in
/-- Inspect only the two actual serialized divisor cells. Every touched cell
is bounded by the serialized length. A positive divisor restores the
original input at the entry of the relocated body. -/
theorem euclidGuard_runs (trace : Bool) (body : Program) (a b : ℕ) :
    let P := guardedEuclid trace body
    let input := EuclidInput a b
    let ini : State := ⟨0,inputMemory input⟩
    ∃ fuel fin, fuel≤5 ∧
      run P ini fuel=some ⟨if b=0 then 5 else 7,fin⟩ ∧
      CellLimit P ini fuel ((serialize input).length+1) ∧
      (if b=0 then outputMatches fin (euclidZeroOutput trace a) else fin=inputMemory input) := by
  let P := guardedEuclid trace body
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
  have f0 : P.getD 0 .halt=.arithmetic .add (.direct 2) (.constant 4) (.direct 0) := rfl
  have f1 : P.getD 1 .halt=.branch .ne (.indirect 0) (.constant 1) 6 := rfl
  have f2 : P.getD 2 .halt=.arithmetic .add (.direct 0) (.constant 1) (.direct 0) := rfl
  have f3 : P.getD 3 .halt=.branch .ne (.indirect 0) (.constant 0) 6 := rfl
  have f4 : P.getD 4 .halt=.arithmetic .add (.constant (if trace then 2 else 1))
      (.constant 0) (.direct 0) := rfl
  have f6 : P.getD 6 .halt=.arithmetic .add (.constant 2) (.constant 0) (.direct 0) := rfl
  have s0 : step P ini=some ⟨1,m1⟩ := by
    change step P ⟨0,m⟩=_
    rw [step,f0]
    simp [IntRAM.read,address,arithmetic,m1,m2]
  have s1 : step P ⟨1,m1⟩=some ⟨if bl=1 then 2 else 6,m1⟩ := by
    rw [step,f1]
    have dif : al+4≠0 := by omega
    have nonneg : 0≤((al+4:ℕ):ℤ) := Int.natCast_nonneg _
    have load : IntRAM.read m1 (.indirect 0)=some (bl:ℤ) := by
      change (if 0≤m1 0 then some (m1 (m1 0).toNat) else none)=_
      rw [show m1 0=((al+4:ℕ):ℤ) by simp [m1],if_pos nonneg,Int.toNat_natCast]
      simp [m1,Function.update_of_ne dif,mw]
    change (IntRAM.read m1 (.indirect 0)).bind (fun v =>
      some (⟨if comparison .ne v 1 then 6 else 2,m1⟩ : State)) = _
    rw [load]
    simp [comparison]
  have r1 : run P ini 1=some ⟨1,m1⟩ := s0
  have cap11 : CellLimit P ini 1 B := guard_single_cap _ _ _ _ s0 cap0 cap1
  have r2 : run P ini 2=some ⟨if bl=1 then 2 else 6,m1⟩ := nextEuclid r1 s1
  have cap22 : CellLimit P ini 2 B := cellLimit_append r1 cap11
    (guard_single_cap _ _ _ _ s1 cap1 cap1)
  have restore {z : ℤ} : step P ⟨6,Function.update m 0 z⟩=some ⟨7,m⟩ := by
    rw [step,f6]
    have h : Function.update m 0 2 = m := by nth_rw 1 [← m0]; exact Function.update_eq_self _ _
    simp [IntRAM.read,address,arithmetic,h,Function.update_idem]
  by_cases wide : bl≠1
  · have bz : b≠0 := by intro e; subst b; exact wide (by decide)
    rw [if_neg wide] at r2
    have s := (restore (z:=((al+4:ℕ):ℤ)))
    have u := nextEuclid r2 s
    have lim := cellLimit_append r2 cap22 (guard_single_cap _ _ _ _ s cap1 cap0)
    exact ⟨3,m,by decide,by simpa only [if_neg bz] using u,lim,by rw [if_neg bz]⟩
  · have width : bl=1 := by simpa using wide
    rw [if_pos width] at r2
    have s2 : step P ⟨2,m1⟩=some ⟨3,m2'⟩ := by
      rw [step,f2]
      simp [IntRAM.read,address,arithmetic,m1,m2'] <;> ring_nf
    have r3 := nextEuclid r2 s2
    have limit3 := cellLimit_append r2 cap22 (guard_single_cap _ _ _ _ s2 cap1 cap2)
    have s3 : step P ⟨3,m2'⟩=some ⟨if bit=0 then 4 else 6,m2'⟩ := by
      rw [step,f3]
      have dif : al+5≠0 := by omega
      have nonneg : 0≤((al+5:ℕ):ℤ) := Int.natCast_nonneg _
      have load : IntRAM.read m2' (.indirect 0)=some (bit:ℤ) := by
        change (if 0≤m2' 0 then some (m2' (m2' 0).toNat) else none)=_
        rw [show m2' 0=((al+5:ℕ):ℤ) by simp [m2'],if_pos nonneg,Int.toNat_natCast]
        simp [m2',m1,Function.update_of_ne dif,mb]
      change (IntRAM.read m2' (.indirect 0)).bind (fun v =>
        some (⟨if comparison .ne v 0 then 6 else 4,m2'⟩ : State)) = _
      rw [load]
      simp [comparison]
    have r4 := nextEuclid r3 s3
    have limit4 := cellLimit_append r3 limit3 (guard_single_cap _ _ _ _ s3 cap2 cap2)
    by_cases bz : b=0
    · have bit0 : bit=0 := ((euclid_zero_encoding b).mpr bz).2
      rw [if_pos bit0] at r4
      let result := Function.update m 0 (if trace then 2 else 1)
      have final : step P ⟨4,m2'⟩=some ⟨5,result⟩ := by
        rw [step,f4]
        simp [IntRAM.read,address,arithmetic,m1,m2',result,Function.update_idem]
      have cap : ∀ j, (result j).natAbs≤B := list_update_limit cap0 (by cases trace <;> simp <;> omega)
      refine ⟨5,result,le_rfl,?_,cellLimit_append r4 limit4 (guard_single_cap _ _ _ _ final cap2 cap),?_⟩
      · simpa only [if_pos bz] using nextEuclid r4 final
      · rw [if_pos bz]
        simpa only [result,m,I,bz] using guard_output trace a
    · have bn : bit≠0 := fun j => bz ((euclid_zero_encoding b).mp ⟨width,j⟩)
      rw [if_neg bn] at r4
      have same : m2'=Function.update m 0 ((al+5:ℕ):ℤ) := Function.update_idem ..
      have tail : step P ⟨6,m2'⟩=some ⟨7,m⟩ := by rw [same]; exact restore
      refine ⟨5,m,le_rfl,?_,cellLimit_append r4 limit4 (guard_single_cap _ _ _ _ tail cap2 cap0),?_⟩
      · simpa only [if_neg bz] using nextEuclid r4 tail
      · rw [if_neg bz]

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision
open ANTLocal ANTLocal.IntRAM

def euclidResult (trace : Bool) (a b : ℕ) : List ℤ :=
  if trace then (Euclid.trace a b).map (fun row => (row.r:ℤ)) else [(Nat.gcd a b:ℤ)]

theorem euclidResult_zero (trace : Bool) (a : ℕ) :
    euclidResult trace a 0=euclidZeroOutput trace a := by
  cases trace <;> simp [euclidResult,euclidZeroOutput,Euclid.trace]

def PositiveEuclidCertificate (trace : Bool) (body : Program) (K C : ℕ) : Prop :=
  ∀ a b : ℕ, 0<b → b≤a →
    let I := EuclidInput a b
    let ini : State := ⟨0,inputMemory I⟩
    ∃ fuel final, fuel≤K*bitLength a*bitLength b ∧
      run body ini fuel=some final ∧ body.getD final.pc .halt=.halt ∧
      outputMatches final.memory (euclidResult trace a b) ∧
      CellLimit body ini fuel (C*((serialize I).length+1)^2)

theorem cellLimit_le {P : Program} {s : State} {n B D : ℕ}
    (h : CellLimit P s n B) (hle : B≤D) : CellLimit P s n D :=
  fun elapsed timeOK state reaches j => (h elapsed timeOK state reaches j).trans hle

theorem universal_guarded_euclid (trace : Bool) (body : Program) (K C : ℕ) (Cpos : 0<C)
    (positive : PositiveEuclidCertificate trace body K C) :
    ∀ a b : ℕ, b≤a →
      ComputesWithin (guardedEuclid trace body) (EuclidInput a b) (euclidResult trace a b)
        (((K+6:ℕ):ℝ)*(bitLength a:ℝ)*(bitLength b:ℝ)) C 2 := by
  intro a b order
  let P := guardedEuclid trace body
  let I := EuclidInput a b
  let m := inputMemory I
  let ini : State := ⟨0,m⟩
  let n := (serialize I).length
  let X := bitLength a
  let Y := bitLength b
  have lens : 1≤X ∧ 1≤Y := ⟨Nat.le_max_left _ _,Nat.le_max_left _ _⟩
  have prod : 1≤X*Y := by simpa using Nat.mul_le_mul lens.1 lens.2
  have size : n+1 ≤ C*(n+1)^2 := by
    have sq : n+1 ≤ (n+1)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact sq.trans (Nat.le_mul_of_pos_left _ Cpos)
  have capToTime (e : ℕ) : C*(n+1)^2≤C*(n+e+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨g,initial,clock0,arrive,cap0,kind⟩ := euclidGuard_runs trace body a b
  have cap : CellLimit P ini g (C*(n+1)^2) := cellLimit_le cap0 size
  have finalTime : K*X*Y + 6 ≤ (K+6)*X*Y := by
    have six : 6 ≤ 6*(X*Y) := by simpa using Nat.mul_le_mul_left 6 prod
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 6]
    exact Nat.add_le_add_left six _
  by_cases z : b=0
  · rw [if_pos z] at arrive kind
    let fin : State := ⟨5,initial⟩
    have timeBound : g+1≤(K+6)*X*Y := by omega
    have halt : P.getD fin.pc .halt=.halt := rfl
    have correct : outputMatches fin.memory (euclidResult trace a b) := by rw [z,euclidResult_zero]; exact kind
    refine ⟨g+1,?_,g,fin,rfl,arrive,halt,correct,?_⟩
    · exact_mod_cast timeBound
    · intro elapsed he state rs j
      exact (cap elapsed he state rs j).trans (capToTime elapsed)
  · rw [if_neg z] at arrive kind
    obtain ⟨f,s,clock1,reaches,halt,out,bodyCap⟩ := positive a b (Nat.pos_of_ne_zero z) order
    have atBody : run P ini g = some (euclidPlace 7 ini) := by rw [arrive,kind]; rfl
    have tail : run P (euclidPlace 7 ini) f = some (euclidPlace 7 s) := by
      rw [euclid_run_placed,reaches]; rfl
    have runAll : run P ini (g+f)=some (euclidPlace 7 s) := by
      rw [euclid_run_add,atBody]; exact tail
    have timeBound : g+f+1≤(K+6)*X*Y := by
      change f≤K*X*Y at clock1
      omega
    have endHalt : P.getD (euclidPlace 7 s).pc .halt=.halt := by
      change P.getD (7+s.pc) .halt=.halt
      rw [guarded_fetch,halt]
      rfl
    have total := cellLimit_append atBody cap (euclid_placed_cap trace body ini f _ bodyCap)
    refine ⟨g+f+1,?_,g+f,euclidPlace 7 s,rfl,runAll,endHalt,out,?_⟩
    · exact_mod_cast timeBound
    · intro elapsed he state rs j
      exact (total elapsed he state rs j).trans (capToTime elapsed)

end ANT.Ch4.AdaptiveDivision
end


@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

/-- The single conditional subtraction produces exactly the next prefix remainder. -/
theorem next_prefix_remainder (x d j : ℕ) (hd : 0 < d) :
    let r := (x / 2 ^ (j + 1)) % d
    let bit := (x / 2 ^ j) % 2
    let y := (2 * r + bit : ℕ)
    (if (y : ℤ) < (d : ℤ) then (y : ℤ) else (y : ℤ) - (d : ℤ)) =
      (((x / 2 ^ j) % d : ℕ) : ℤ) := by
  dsimp only
  let p := x / 2 ^ (j + 1)
  let r := p % d
  let bit := (x / 2 ^ j) % 2
  let y := 2*r + bit
  have step : x / 2 ^ j = 2*p + bit := nextPrefix x j
  have divisor : r + d*(p/d) = p := Nat.mod_add_div p d
  have eq : x / 2 ^ j = y + d*(2*(p/d)) := by
    calc
      x / 2 ^ j = 2*p + bit := step
      _ = 2*(r + d*(p/d)) + bit := congrArg (fun n : ℕ => 2*n+bit) divisor.symm
      _ = _ := by dsimp only [y]; ring
  have reduced : (x / 2 ^ j) % d = y % d := by
    rw [eq, Nat.add_mul_mod_self_left]
  have bitSmall : bit < 2 := Nat.mod_lt _ (by decide)
  have remSmall : r < d := Nat.mod_lt p hd
  have narrow : y < 2*d := by dsimp [y]; omega
  change (if (y : ℤ) < (d : ℤ) then (y : ℤ) else (y : ℤ) - (d : ℤ)) =
    (((x / 2 ^ j) % d : ℕ) : ℤ)
  rw [reduced]
  by_cases h : y < d
  · rw [Nat.mod_eq_of_lt h, if_pos (by exact_mod_cast h)]
  · have enough : d ≤ y := Nat.le_of_not_gt h
    have rem : y % d = y - d := by
      rw [Nat.mod_eq_sub_mod enough, Nat.mod_eq_of_lt (by omega)]
    rw [if_neg (by exact_mod_cast h), ← Nat.cast_sub enough, rem]

end ANT.Ch4.AdaptiveDivision
end


@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM TwoSquaresMachine.Timing

private theorem lowDigits_succ (x w : ℕ) :
    x % (2 ^ (w + 1)) = x % (2 ^ w) + 2 ^ w * ((x / 2 ^ w) % 2) := by
  let radix := 2 ^ w
  let q := x / radix
  let low := x % radix
  let bit := q % 2
  have p0 : 0 < radix := Nat.pow_pos (by decide : 0 < 2)
  have lb : low < radix := Nat.mod_lt _ p0
  have bb : bit < 2 := Nat.mod_lt _ (by decide)
  have hb : bit = 0 ∨ bit = 1 := by omega
  have enough : low + radix * bit < 2 ^ (w + 1) := by
    rw [pow_succ]
    change low + radix * bit < radix * 2
    rcases hb with zero|one
    · rw [zero, Nat.mul_zero]; omega
    · rw [one, Nat.mul_one]; omega
  have value : x = (low + radix * bit) + 2 ^ (w + 1) * (q / 2) := calc
    x = low + radix * q := (Nat.mod_add_div x radix).symm
    _ = low + radix * (bit + 2 * (q / 2)) :=
      congrArg (fun n : ℕ => low + radix * n) (Nat.mod_add_div q 2).symm
    _ = _ := by rw [pow_succ]; change _ = (low + radix * bit) + radix * 2 * (q / 2); ring
  calc
    x % (2 ^ (w + 1)) = ((low + radix * bit) + 2 ^ (w + 1) * (q / 2)) % (2 ^ (w + 1)) :=
      congrArg (fun z : ℕ => z % (2 ^ (w + 1))) value
    _ = _ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt enough]

/-- The protected padded numerator slice decodes to the truncated high prefix. -/
theorem highPrefix_value (m : Memory) (x base start width : ℕ)
    (digits : ∀ i < width, m (base + i) = (((x / 2 ^ (start + i)) % 2 : ℕ) : ℤ)) :
    wordValue m base width = (((x / 2 ^ start) % 2 ^ width : ℕ) : ℤ) := by
  induction width with
  | zero => simp [wordValue]
  | succ w ih =>
      rw [wordValue, ih (fun i hi => digits i (by omega)), digits w (by omega)]
      have peel : x / 2 ^ (start + w) = (x / 2 ^ start) / 2 ^ w := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [peel]
      have eq := congrArg (fun n : ℕ => (n : ℤ)) (lowDigits_succ (x / 2 ^ start) w)
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using eq.symm

end ANT.Ch4.AdaptiveDivision
end


@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

abbrev scanRemainder := 32
abbrev scanDivisor := 33
abbrev scanNumerator := 34
abbrev scanWidth := 35
abbrev scanDigit := 36
abbrev scanCursor := 37

def scanPrefix (pc : ℕ) : Program :=
  [.branch .eq (.direct scanCursor) (.constant 0) (pc + 50),
   .arithmetic .sub (.direct scanCursor) (.constant 1) (.direct scanCursor),
   .arithmetic .add (.direct scanNumerator) (.direct scanCursor) (.direct ptr),
   .arithmetic .add (.indirect ptr) (.constant 0) (.direct scanDigit),
   .arithmetic .add (.direct scanWidth) (.constant 0) (.direct span)]

/-- Scan the remaining low numerator columns. The width, bank pointers and
cursor survive the shifted comparison/subtraction body. -/
def scanBlock : Block :=
  ⟨50, fun pc => ((scanPrefix pc).map Instr.deterministic) ++
    ((columnBlock scanRemainder scanDivisor scanWidth scanDigit outerBit).emit (pc + 5) ++ [jump pc])⟩

structure ScanBanks (a b u w t : ℕ) : Prop where
  remainder : 64 ≤ a
  divisor : 64 ≤ b
  numerator : 64 ≤ u
  apartDiv : a + w ≤ b ∨ b + w ≤ a
  apartNum : a + w ≤ u ∨ u + t ≤ a

/-- A live scan stores the reduced residue of the processed high prefix and
keeps the original digits available for the next cursor value. -/
structure ScanReady (m : Memory) (a b u w t x d j : ℕ) : Prop where
  remPtr : m scanRemainder = (a : ℤ)
  divPtr : m scanDivisor = (b : ℤ)
  numPtr : m scanNumerator = (u : ℤ)
  activeWidth : m scanWidth = (w : ℤ)
  left : m scanCursor = (j : ℤ)
  remBinary : ∀ i < w, m (a + i) = 0 ∨ m (a + i) = 1
  divBinary : ∀ i < w, m (b + i) = 0 ∨ m (b + i) = 1
  remValue : wordValue m a w = (((x / 2 ^ j) % d : ℕ) : ℤ)
  divValue : wordValue m b w = (d : ℤ)
  numerals : ∀ i < t, m (u + i) = (((x / 2 ^ i) % 2 : ℕ) : ℤ)

def ScanFrame (before after : Memory) (a w : ℕ) : Prop :=
  ∀ k, 32 ≤ k → k ≠ scanDigit → k ≠ scanCursor → (k < a ∨ a + w ≤ k) → after k = before k

private theorem scanFrameTrans {a w : ℕ} {m s t : Memory}
    (first : ScanFrame m s a w) (last : ScanFrame s t a w) : ScanFrame m t a w :=
  fun k hk d c h => (last k hk d c h).trans (first k hk d c h)

private theorem scanPrefixCode (pc : ℕ) :
    deterministicCode (scanBlock.emit pc) =
      scanPrefix pc ++ (deterministicCode
        ((columnBlock scanRemainder scanDivisor scanWidth scanDigit outerBit).emit (pc + 5)) ++
        [.branch .eq (.constant 0) (.constant 0) pc]) := by
  simp only [scanBlock, deterministicCode, List.map_append, List.map_map]
  rfl

private theorem scanSubblock {P : Program} {pc : ℕ} (whole : Occurs P pc scanBlock) :
    Occurs P (pc + 5) (columnBlock scanRemainder scanDivisor scanWidth scanDigit outerBit) := by
  intro i
  have hi : i.val < 44 := i.isLt
  have h := whole ⟨5 + i.val, by change 5 + i.val < 50; omega⟩
  change P.getD (pc + (5 + i.val)) .halt =
    (deterministicCode (scanBlock.emit pc)).getD (5 + i.val) .halt at h
  have ls : (scanPrefix pc).length = 5 := rfl
  have lc : (deterministicCode
      ((columnBlock scanRemainder scanDivisor scanWidth scanDigit outerBit).emit (pc + 5))).length = 44 := rfl
  rw [scanPrefixCode, getD_after _ _ _ _ (by rw [ls]; omega), ls, Nat.add_sub_cancel_left,
    getD_before _ _ _ _ (by rw [lc]; exact i.isLt)] at h
  simpa only [Nat.add_assoc] using h

private theorem scanValueCongr {m n : Memory} {a w : ℕ}
    (h : ∀ i < w, n (a + i) = m (a + i)) : wordValue n a w = wordValue m a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
      rw [wordValue, wordValue, h w (by omega), ih (fun i hi => h i (by omega))]

set_option maxHeartbeats 900000 in
-- The low setup instructions precede the previously verified full column.
theorem scanCycle_run (P : Program) (pc a b u w t x d j : ℕ) (m : Memory)
    (location : Occurs P pc scanBlock) (banks : ScanBanks a b u w t)
    (ready : ScanReady m a b u w t x d (j + 1)) (remaining : j < t)
    (positive : 0 < d) (fits : 2 * (d : ℤ) ≤ 2 ^ w) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc,out⟩ (20 + 32 * w) ∧
      ScanReady out a b u w t x d j ∧ ScanFrame m out a w := by
  let bit := (((x / 2 ^ j) % 2 : ℕ) : ℤ)
  let m1 := Function.update m scanCursor (j : ℤ)
  let m2 := Function.update m1 ptr ((u + j : ℕ) : ℤ)
  let m3 := Function.update m2 scanDigit bit
  let m4 := Function.update m3 span (w : ℤ)
  have f0 : P.getD pc .halt = .branch .eq (.direct scanCursor) (.constant 0) (pc + 50) := location ⟨0, by change 0 < 50; decide⟩
  have f1 : P.getD (pc + 1) .halt =
      .arithmetic .sub (.direct scanCursor) (.constant 1) (.direct scanCursor) := location ⟨1, by change 1 < 50; decide⟩
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct scanNumerator) (.direct scanCursor) (.direct ptr) := location ⟨2, by change 2 < 50; decide⟩
  have f3 : P.getD (pc + 3) .halt =
      .arithmetic .add (.indirect ptr) (.constant 0) (.direct scanDigit) := location ⟨3, by change 3 < 50; decide⟩
  have f4 : P.getD (pc + 4) .halt =
      .arithmetic .add (.direct scanWidth) (.constant 0) (.direct span) := location ⟨4, by change 4 < 50; decide⟩
  have again : P.getD (pc + 49) .halt = .branch .eq (.constant 0) (.constant 0) pc := location ⟨49, by change 49 < 50; decide⟩
  have enter : Path P ⟨pc,m⟩ ⟨pc + 1,m⟩ 1 := by
    apply path1
    rw [step, f0]
    simp [ANTLocal.IntRAM.read, comparison, ready.left]
    omega
  have decrement : Path P ⟨pc + 1,m⟩ ⟨pc + 2,m1⟩ 1 := by
    apply path1
    rw [step, f1]
    simp [ANTLocal.IntRAM.read, address, arithmetic, ready.left, m1]
  have pointer : Path P ⟨pc + 2,m1⟩ ⟨pc + 3,m2⟩ 1 := by
    apply path1
    rw [step, f2]
    simp [ANTLocal.IntRAM.read, address, arithmetic, ready.numPtr, m1, m2, scanCursor, scanNumerator]
  have incoming : m2 (u + j) = bit := by
    have many : 64 ≤ u + j := by have h := banks.numerator; omega
    simpa [m2, m1, Function.update_of_ne (show u + j ≠ ptr by change u + j ≠ 19; omega),
      Function.update_of_ne (show u + j ≠ scanCursor by change u + j ≠ 37; omega), bit]
      using ready.numerals j remaining
  have readActual : ANTLocal.IntRAM.read m2 (.indirect ptr) = some bit := by
    have base : m2 ptr = ((u + j : ℕ) : ℤ) := by simp [m2]
    have index : ((u + j : ℕ) : ℤ).toNat = u + j := by omega
    rw [ANTLocal.IntRAM.read, base, if_pos (Int.natCast_nonneg _), index, incoming]
  have bitLoad : Path P ⟨pc + 3,m2⟩ ⟨pc + 4,m3⟩ 1 := by
    apply path1
    rw [step, f3]
    simp only [readActual]
    simp [ANTLocal.IntRAM.read, address, arithmetic, m3]
  have reload : Path P ⟨pc + 4,m3⟩ ⟨pc + 5,m4⟩ 1 := by
    apply path1
    rw [step, f4]
    simp [ANTLocal.IntRAM.read, address, arithmetic, m4, m3, m2, m1, ready.activeWidth,
      scanWidth, scanDigit, scanCursor, ptr]
  have controls (k : ℕ) (hk : 32 ≤ k) (hd : k ≠ scanDigit) (hc : k ≠ scanCursor) : m4 k = m k := by
    simp [m4, m3, m2, m1, Function.update_of_ne hd, Function.update_of_ne hc,
      Function.update_of_ne (show k ≠ span by change k ≠ 5; omega),
      Function.update_of_ne (show k ≠ ptr by change k ≠ 19; omega)]
  have digit : m4 scanDigit = bit := by simp [m4,m3,span,scanDigit]
  have cursor : m4 scanCursor = (j : ℤ) := by
    simp [m4,m3,m2,m1,span,scanDigit,scanCursor,ptr]
  have bitOk : bit = 0 ∨ bit = 1 := by
    have h : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hh : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
    rcases hh with z|o
    · exact .inl (congrArg (fun n : ℕ => (n : ℤ)) z)
    · exact .inr (congrArg (fun n : ℕ => (n : ℤ)) o)
  have wordA (i : ℕ) (_ : i < w) : m4 (a + i) = m (a + i) := by
    have h := banks.remainder
    apply controls <;> try omega
    · change a + i ≠ 36; omega
    · change a + i ≠ 37; omega
  have wordB (i : ℕ) (_ : i < w) : m4 (b + i) = m (b + i) := by
    have h := banks.divisor
    apply controls <;> try omega
    · change b + i ≠ 36; omega
    · change b + i ≠ 37; omega
  have va : wordValue m4 a w = (((x / 2 ^ (j + 1)) % d : ℕ) : ℤ) :=
    (scanValueCongr wordA).trans ready.remValue
  have vb : wordValue m4 b w = (d : ℤ) := (scanValueCongr wordB).trans ready.divValue
  have ha := banks.remainder
  have hb := banks.divisor
  obtain ⟨out, ran, _, value, _, digits, frame⟩ := column_run P (pc + 5)
    scanRemainder scanDivisor scanWidth scanDigit outerBit a b w m4 bit (scanSubblock location)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change 32 < a; omega) (by change 33 < a; omega) ha (by omega) banks.apartDiv
    (.inl (by change 35 < a; omega)) (.inl (by change 36 < a; omega))
    ((controls _ (by decide) (by decide) (by decide)).trans ready.remPtr)
    ((controls _ (by decide) (by decide) (by decide)).trans ready.divPtr)
    (by simp [m4]) ((controls _ (by decide) (by decide) (by decide)).trans ready.activeWidth)
    digit bitOk (fun i hi => by rw [wordA i hi]; exact ready.remBinary i hi)
    (fun i hi => by rw [wordB i hi]; exact ready.divBinary i hi)
    (by rw [vb]; exact_mod_cast positive)
    (by rw [va, vb]; exact_mod_cast Nat.mod_lt (x / 2 ^ (j + 1)) positive)
    (by rw [vb]; exact fits)
  have rewind : Path P ⟨pc + 49,out⟩ ⟨pc,out⟩ 1 := by
    apply path1
    rw [step, again]
    simp [ANTLocal.IntRAM.read, comparison]
  have path : Path P ⟨pc,m⟩ ⟨pc,out⟩ (20 + 32 * w) :=
    bound_mono (path_trans (path_trans (path_trans (path_trans (path_trans (path_trans enter
      decrement) pointer) bitLoad) reload) ran) rewind) (by omega)
  have stable : ScanFrame m out a w := fun k hk hd hc ho =>
    (frame k hk ho).trans (controls k hk hd hc)
  have immDiv (i : ℕ) (hi : i < w) : out (b + i) = m (b + i) := by
    apply stable _ (by omega) (by change b + i ≠ 36; omega) (by change b + i ≠ 37; omega)
    rcases banks.apartDiv with left | right
    · exact .inr (by omega)
    · exact .inl (by omega)
  have ur := banks.numerator
  have nums (i : ℕ) (hi : i < t) : out (u + i) = m (u + i) := by
    apply stable _ (by omega) (by change u + i ≠ 36; omega) (by change u + i ≠ 37; omega)
    rcases banks.apartNum with left | right
    · exact .inr (by omega)
    · exact .inl (by omega)
  have keepCursor : out scanCursor = (j : ℤ) :=
    (frame _ (by decide) (.inl (by change 37 < a; omega))).trans cursor
  have residue : wordValue out a w = (((x / 2 ^ j) % d : ℕ) : ℤ) := by
    rw [va,vb] at value
    simpa only [bit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      value.trans (next_prefix_remainder x d j positive)
  exact ⟨out,path,⟨
    (stable _ (by decide) (by decide) (by decide) (.inl (by change 32 < a; omega))).trans ready.remPtr,
    (stable _ (by decide) (by decide) (by decide) (.inl (by change 33 < a; omega))).trans ready.divPtr,
    (stable _ (by decide) (by decide) (by decide) (.inl (by change 34 < a; omega))).trans ready.numPtr,
    (stable _ (by decide) (by decide) (by decide) (.inl (by change 35 < a; omega))).trans ready.activeWidth,
    keepCursor,digits,(fun i hi => by rw [immDiv i hi]; exact ready.divBinary i hi),residue,
    (scanValueCongr immDiv).trans ready.divValue,
    (fun i hi => (nums i hi).trans (ready.numerals i hi))⟩,stable⟩

/-- The actual adaptive divider scans all remaining low columns on one tape.
Each loop iteration consumes one saved numerator digit, and the zero-count
branch reaches the continuation without changing any result digit. -/
theorem scanBlock_run (P : Program) (pc a b u w t x d : ℕ) (m : Memory)
    (location : Occurs P pc scanBlock) (banks : ScanBanks a b u w t)
    (ready : ScanReady m a b u w t x d t) (positive : 0 < d)
    (fits : 2 * (d : ℤ) ≤ 2 ^ w) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 50,out⟩ (1 + t * (20 + 32 * w)) ∧
      wordValue out a w = ((x % d : ℕ) : ℤ) ∧ ScanReady out a b u w t x d 0 ∧
      ScanFrame m out a w := by
  let cost := 20 + 32 * w
  have finish (j : ℕ) (hj : j ≤ t) (s : Memory) (live : ScanReady s a b u w t x d j) :
      ∃ out, Path P ⟨pc,s⟩ ⟨pc + 50,out⟩ (1 + j * cost) ∧
        ScanReady out a b u w t x d 0 ∧ ScanFrame s out a w := by
    induction j generalizing s with
    | zero =>
        have test : P.getD pc .halt = .branch .eq (.direct scanCursor) (.constant 0) (pc + 50) :=
          location ⟨0, by change 0 < 50; decide⟩
        have exit : step P ⟨pc,s⟩ = some ⟨pc + 50,s⟩ := by
          rw [step,test]
          simp [ANTLocal.IntRAM.read, comparison, live.left]
        refine ⟨s,?_,live,fun _ _ _ _ _ => rfl⟩
        simpa only [Nat.zero_mul, Nat.add_zero] using path1 exit
    | succ j ih =>
        obtain ⟨inter, step, live', frame⟩ :=
          scanCycle_run P pc a b u w t x d j s location banks live (by omega) positive fits
        obtain ⟨out, arrived, done, rest⟩ := ih (by omega) inter live'
        have p := path_trans step arrived
        have time : cost + (1 + j * cost) = 1 + (j + 1) * cost := by ring
        exact ⟨out, time ▸ p, done, scanFrameTrans frame rest⟩
  obtain ⟨out, ran, h, frame⟩ := finish t le_rfl m ready
  exact ⟨out,ran,by simpa using h.remValue,h,frame⟩

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

abbrev scanSeed := 38

def seedInstructions : Program :=
  [.arithmetic .add (.direct scanNumerator) (.direct scanCursor) (.direct scanSeed),
   .arithmetic .add (.direct scanWidth) (.constant 0) (.direct span)]

/-- Copy the padded high prefix into the restoring remainder bank. -/
def seedBlock : Block :=
  ⟨10, fun pc => seedInstructions.map Instr.deterministic ++
    (copyWord scanSeed scanRemainder).emit (pc + 2)⟩

structure SeedReady (m : Memory) (a b u w t x d : ℕ) : Prop where
  remPtr : m scanRemainder = (a : ℤ)
  divPtr : m scanDivisor = (b : ℤ)
  numPtr : m scanNumerator = (u : ℤ)
  activeWidth : m scanWidth = (w : ℤ)
  cursor : m scanCursor = (t : ℤ)
  divBinary : ∀ i < w, m (b + i) = 0 ∨ m (b + i) = 1
  divValue : wordValue m b w = (d : ℤ)
  inputDigits : ∀ i < t + w, m (u + i) = (((x / 2 ^ i) % 2 : ℕ) : ℤ)

private theorem seedSubblock {P : Program} {pc : ℕ} (whole : Occurs P pc seedBlock) :
    Occurs P (pc + 2) (copyWord scanSeed scanRemainder) := by
  intro i
  have hi : i.val < 8 := i.isLt
  have h := whole ⟨2 + i.val, by change 2 + i.val < 10; omega⟩
  change P.getD (pc + (2 + i.val)) .halt =
    (deterministicCode (seedBlock.emit pc)).getD (2 + i.val) .halt at h
  have assembled : deterministicCode (seedBlock.emit pc) =
      seedInstructions ++ deterministicCode ((copyWord scanSeed scanRemainder).emit (pc + 2)) := by
    simp only [seedBlock, deterministicCode, List.map_append, List.map_map]
    rfl
  rw [assembled, getD_after _ _ _ _ (by change 2 ≤ 2 + i.val; omega),
    show seedInstructions.length = 2 by rfl, Nat.add_sub_cancel_left] at h
  simpa only [Nat.add_assoc] using h

set_option maxHeartbeats 1200000 in
-- Tie the indirect copy to the mathematical truncated high prefix.
theorem seedBlock_run (P : Program) (pc a b u w t x d : ℕ) (m : Memory)
    (location : Occurs P pc seedBlock) (banks : ScanBanks a b u w (t + w))
    (ready : SeedReady m a b u w t x d) (prefixReduced : x / 2 ^ t < d)
    (fits : 2 * (d : ℤ) ≤ 2 ^ w) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 10,out⟩ (4 + 7 * w) ∧ ScanReady out a b u w t x d t ∧
      (∀ k, 32 ≤ k → k ≠ scanSeed → (k < a ∨ a + w ≤ k) → out k = m k) := by
  let s := Function.update m scanSeed ((u + t : ℕ) : ℤ)
  let q := Function.update s span (w : ℤ)
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct scanNumerator) (.direct scanCursor) (.direct scanSeed) :=
    location ⟨0, by change 0 < 10; decide⟩
  have f1 : P.getD (pc + 1) .halt =
      .arithmetic .add (.direct scanWidth) (.constant 0) (.direct span) :=
    location ⟨1, by change 1 < 10; decide⟩
  have r0 : Path P ⟨pc,m⟩ ⟨pc + 1,s⟩ 1 := by
    apply path1
    rw [step, f0]
    simp [ANTLocal.IntRAM.read, address, arithmetic, ready.numPtr, ready.cursor,s]
  have r1 : Path P ⟨pc + 1,s⟩ ⟨pc + 2,q⟩ 1 := by
    apply path1
    rw [step, f1]
    simp [ANTLocal.IntRAM.read, address, arithmetic, s,q,ready.activeWidth,scanWidth,scanSeed]
  have aBig := banks.remainder
  have bBig := banks.divisor
  have uBig := banks.numerator
  have regs (k : ℕ) (hk : 32 ≤ k) (neq : k ≠ scanSeed) : q k = m k := by
    simp [q,s,Function.update_of_ne neq,Function.update_of_ne (show k ≠ span by change k ≠ 5; omega)]
  have source : q scanSeed = ((u + t : ℕ) : ℤ) := by simp [q,s,span,scanSeed]
  have target : q scanRemainder = (a : ℤ) :=
    (regs _ (by decide) (by decide)).trans ready.remPtr
  have placedCopy : Occurs P (pc + 2) (if true then copyWord scanSeed scanRemainder
      else clearWord scanRemainder) := seedSubblock location
  have disjoint : compatibleWords (u + t) a w := by
    rcases banks.apartNum with left|right
    · exact .inr (.inr (by omega))
    · exact .inr (.inl (by omega))
  obtain ⟨out,copy,frame,digits⟩ := wordMove_run true P (pc + 2) scanSeed scanRemainder (u + t) a w q
    placedCopy source target (by simp [q]) (by decide) (by change 38 < a; omega)
    (by decide) (by change 32 < a; omega) (by omega) aBig disjoint
  have stable (k : ℕ) (hk : 32 ≤ k) (neq : k ≠ scanSeed) (away : k < a ∨ a + w ≤ k) :
      out k = m k := by
    have here : out k = q k := frame _ (by change k ≠ 19; omega) (by change k ≠ 15; omega)
      (by change k ≠ 13; omega) (by change k ≠ 18; omega) away
    exact here.trans (regs _ hk neq)
  have copied (i : ℕ) (hi : i < w) :
      out (a + i) = (((x / 2 ^ (t + i)) % 2 : ℕ) : ℤ) := by
    have h := digits i hi
    change out (a + i) = (if true then q (u + t + i) else 0) at h
    rw [if_pos rfl, Nat.add_assoc, regs _ (by omega) (by change u + (t + i) ≠ 38; omega)] at h
    exact h.trans (ready.inputDigits (t + i) (by omega))
  have divFrame (i : ℕ) (hi : i < w) : out (b + i) = m (b + i) := by
    apply stable _ (by omega) (by change b + i ≠ 38; omega)
    rcases banks.apartDiv with left|right
    · exact .inr (by omega)
    · exact .inl (by omega)
  have nFrame (i : ℕ) (hi : i < t) : out (u + i) = m (u + i) := by
    apply stable _ (by omega) (by change u + i ≠ 38; omega)
    rcases banks.apartNum with left|right
    · exact .inr (by omega)
    · exact .inl (by omega)
  have binary (i : ℕ) (hi : i < w) : out (a + i) = 0 ∨ out (a + i) = 1 := by
    rw [copied i hi]
    have small : (x / 2 ^ (t + i)) % 2 < 2 := Nat.mod_lt _ (by decide)
    have cases : (x / 2 ^ (t + i)) % 2 = 0 ∨ (x / 2 ^ (t + i)) % 2 = 1 := by omega
    rcases cases with zero|one
    · exact .inl (congrArg (fun n : ℕ => (n : ℤ)) zero)
    · exact .inr (congrArg (fun n : ℕ => (n : ℤ)) one)
  have actual : wordValue out a w = (((x / 2 ^ t) % d : ℕ) : ℤ) := by
    have bound : 2 * d ≤ 2 ^ w := by exact_mod_cast fits
    rw [highPrefix_value out x a t w copied, Nat.mod_eq_of_lt prefixReduced,
      Nat.mod_eq_of_lt (by omega : x / 2 ^ t < 2 ^ w)]
  refine ⟨out, ?_, ⟨?_,?_,?_,?_,?_,binary,?_,actual,?_,?_⟩, stable⟩
  · have copy' : Path P ⟨pc + 2,q⟩ ⟨pc + 10,out⟩ (2 + 7 * w) := copy
    exact bound_mono (path_trans (path_trans r0 r1) copy') (by omega)
  · exact (stable _ (by decide) (by decide) (.inl (by change 32 < a; omega))).trans ready.remPtr
  · exact (stable _ (by decide) (by decide) (.inl (by change 33 < a; omega))).trans ready.divPtr
  · exact (stable _ (by decide) (by decide) (.inl (by change 34 < a; omega))).trans ready.numPtr
  · exact (stable _ (by decide) (by decide) (.inl (by change 35 < a; omega))).trans ready.activeWidth
  · exact (stable _ (by decide) (by decide) (.inl (by change 37 < a; omega))).trans ready.cursor
  · intro i hi
    rw [divFrame i hi]
    exact ready.divBinary i hi
  · exact (scanValueCongr divFrame).trans ready.divValue
  · intro i hi
    exact (nFrame i hi).trans (ready.inputDigits i (by omega))

/-- Adaptive binary remainder on one physical tape, from input prefix copy
through the last restoring column. -/
def adaptiveRemainderBlock : Block :=
  ⟨60, fun pc => seedBlock.emit pc ++ scanBlock.emit (pc + 10)⟩

private theorem adaptiveSeedLoc {P : Program} {pc : ℕ}
    (location : Occurs P pc adaptiveRemainderBlock) : Occurs P pc seedBlock := by
  intro i
  have i10 : i.val < 10 := i.isLt
  have h := location ⟨i.val, by change i.val < 60; omega⟩
  change P.getD (pc + i.val) .halt = (deterministicCode (adaptiveRemainderBlock.emit pc)).getD i.val .halt at h
  have equal : deterministicCode (adaptiveRemainderBlock.emit pc) =
      deterministicCode (seedBlock.emit pc) ++ deterministicCode (scanBlock.emit (pc + 10)) := by
    simp [adaptiveRemainderBlock, deterministicCode, List.map_append]
  rw [equal, getD_before _ _ _ _ (by change i.val < 10; exact i10)] at h
  exact h

private theorem adaptiveScanLoc {P : Program} {pc : ℕ}
    (location : Occurs P pc adaptiveRemainderBlock) : Occurs P (pc + 10) scanBlock := by
  intro i
  have i50 : i.val < 50 := i.isLt
  have h := location ⟨10 + i.val, by change 10 + i.val < 60; omega⟩
  change P.getD (pc + (10 + i.val)) .halt =
    (deterministicCode (adaptiveRemainderBlock.emit pc)).getD (10 + i.val) .halt at h
  have equal : deterministicCode (adaptiveRemainderBlock.emit pc) =
      deterministicCode (seedBlock.emit pc) ++ deterministicCode (scanBlock.emit (pc + 10)) := by
    simp [adaptiveRemainderBlock, deterministicCode, List.map_append]
  rw [equal, getD_after _ _ _ _ (by change 10 ≤ 10 + i.val; omega),
    show (deterministicCode (seedBlock.emit pc)).length = 10 by rfl, Nat.add_sub_cancel_left] at h
  simpa only [Nat.add_assoc] using h

theorem adaptiveRemainder_run (P : Program) (pc a b u w t x d : ℕ) (m : Memory)
    (location : Occurs P pc adaptiveRemainderBlock) (banks : ScanBanks a b u w (t + w))
    (ready : SeedReady m a b u w t x d) (prefixReduced : x / 2^t < d)
    (fits : 2 * (d : ℤ) ≤ 2 ^ w) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 60,out⟩ (5 + 7 * w + t * (20 + 32 * w)) ∧
      wordValue out a w = ((x%d : ℕ) : ℤ) ∧ ScanReady out a b u w t x d 0 ∧
      (∀ k, 32 ≤ k → k ≠ scanDigit → k ≠ scanCursor → k ≠ scanSeed →
        (k < a ∨ a + w ≤ k) → out k = m k) := by
  have positive : 0 < d := (Nat.zero_le _).trans_lt prefixReduced
  have small : ScanBanks a b u w t := by
    refine ⟨banks.remainder,banks.divisor,banks.numerator,banks.apartDiv,?_⟩
    rcases banks.apartNum with l|r
    · exact .inl l
    · exact .inr (by omega)
  obtain ⟨mid,setup,prepared,seedFrame⟩ := seedBlock_run P pc a b u w t x d m
    (adaptiveSeedLoc location) banks ready prefixReduced fits
  obtain ⟨out,ran,value,finished,frame⟩ := scanBlock_run P (pc + 10) a b u w t x d mid
    (adaptiveScanLoc location) small prepared positive fits
  refine ⟨out,bound_mono (path_trans setup ran) (by omega),value,finished,?_⟩
  intro i hi dg cur src away
  exact (frame i hi dg cur away).trans (seedFrame i hi src away)

end ANT.Ch4.AdaptiveDivision
end


@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

abbrev trimmedWidth := 39

def trimInstructions (pc : ℕ) : Program :=
  [.arithmetic .add (.direct scanWidth) (.constant 0) (.direct trimmedWidth),
   .branch .eq (.direct trimmedWidth) (.constant 0) (pc + 7),
   .arithmetic .add (.direct scanRemainder) (.direct trimmedWidth) (.direct ptr),
   .arithmetic .sub (.direct ptr) (.constant 1) (.direct ptr),
   .branch .ne (.indirect ptr) (.constant 0) (pc + 7),
   .arithmetic .sub (.direct trimmedWidth) (.constant 1) (.direct trimmedWidth),
   .branch .eq (.constant 0) (.constant 0) (pc + 1)]

/-- Find the canonical active length, returning zero for the all-zero word. -/
def trimBlock : Block := ⟨7, fun pc => (trimInstructions pc).map Instr.deterministic⟩

private theorem trimDropZeros (m : Memory) (a k w : ℕ) (small : k ≤ w)
    (zeros : ∀ i < w, k ≤ i → m (a + i) = 0) : wordValue m a w = wordValue m a k := by
  induction w with
  | zero => rw [show k = 0 by omega]
  | succ w ih =>
      by_cases hit : k = w + 1
      · rw [hit]
      · rw [wordValue, zeros w (by omega) (by omega), mul_zero, add_zero]
        exact ih (by omega) (fun i hi hk => zeros i (by omega) hk)

/-- A nonzero top digit and the tested zero suffix determine the exact
canonical serialized length of the represented natural number. -/
theorem trimWidth_correct (m : Memory) (a w k x : ℕ) (small : k ≤ w)
    (value : wordValue m a w = (x : ℤ))
    (binary : ∀ i < w, m (a + i) = 0 ∨ m (a + i) = 1)
    (zeroes : ∀ i < w, k ≤ i → m (a + i) = 0)
    (top : k = 0 ∨ m (a + (k-1)) = 1) : k = x.size := by
  have narrowed := trimDropZeros m a k w small zeroes
  rw [narrowed] at value
  cases k with
  | zero =>
      have hx : x = 0 := by
        change (0 : ℤ) = (x : ℤ) at value
        exact_mod_cast value.symm
      simp [hx]
  | succ j =>
      have hit : m (a + j) = 1 := by simpa using top
      have lower := (digits_value_range m a j (fun i hi => binary i (by omega))).1
      have upper := (digits_value_range m a (j + 1) (fun i hi => binary i (by omega))).2
      have lowInt : (2 : ℤ)^j ≤ (x : ℤ) := by
        rw [← value,wordValue,hit,mul_one]
        omega
      have hiInt : (x : ℤ) < (2 : ℤ)^(j + 1) := by rwa [value] at upper
      have loNat : (2 : ℕ)^j ≤ x := by exact_mod_cast lowInt
      have hiNat : x < (2 : ℕ)^(j + 1) := by exact_mod_cast hiInt
      exact Nat.le_antisymm (Nat.succ_le_of_lt (Nat.lt_size.mpr loNat)) (Nat.size_le.mpr hiNat)

set_option maxHeartbeats 1000000 in
-- Count each real test and each real cursor advance before using its index.
theorem trimBlock_run (P : Program) (pc a w x : ℕ) (m : Memory)
    (loc : Occurs P pc trimBlock) (large : 64 ≤ a)
    (base : m scanRemainder = (a : ℤ)) (spanOK : m scanWidth = (w : ℤ))
    (value : wordValue m a w = (x : ℤ))
    (binary : ∀ i < w, m (a + i) = 0 ∨ m (a + i) = 1) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 7,out⟩ (2 + 6 * w) ∧
      out trimmedWidth = (x.size : ℤ) ∧ ∀ i, i ≠ ptr → i ≠ trimmedWidth → out i = m i := by
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct scanWidth) (.constant 0) (.direct trimmedWidth) :=
    loc ⟨0, by change 0 < 7; decide⟩
  have f1 : P.getD (pc + 1) .halt = .branch .eq (.direct trimmedWidth) (.constant 0) (pc + 7) :=
    loc ⟨1, by change 1 < 7; decide⟩
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct scanRemainder) (.direct trimmedWidth) (.direct ptr) :=
    loc ⟨2, by change 2 < 7; decide⟩
  have f3 : P.getD (pc + 3) .halt = .arithmetic .sub (.direct ptr) (.constant 1) (.direct ptr) :=
    loc ⟨3, by change 3 < 7; decide⟩
  have f4 : P.getD (pc + 4) .halt = .branch .ne (.indirect ptr) (.constant 0) (pc + 7) :=
    loc ⟨4, by change 4 < 7; decide⟩
  have f5 : P.getD (pc + 5) .halt =
      .arithmetic .sub (.direct trimmedWidth) (.constant 1) (.direct trimmedWidth) :=
    loc ⟨5, by change 5 < 7; decide⟩
  have f6 : P.getD (pc + 6) .halt = .branch .eq (.constant 0) (.constant 0) (pc + 1) :=
    loc ⟨6, by change 6 < 7; decide⟩
  let hit (u v : Memory) : Prop := ∀ i, i ≠ ptr → i ≠ trimmedWidth → v i = u i
  have lo (i : ℕ) : a + i ≠ ptr := by change a + i ≠ 19; omega
  have hi (i : ℕ) : a + i ≠ trimmedWidth := by change a + i ≠ 39; omega
  have tighten (j : ℕ) (valid : j ≤ w) (u : Memory)
      (width : u trimmedWidth = (j : ℤ)) (uFrame : hit m u)
      (zeros : ∀ i < w, j ≤ i → m (a + i) = 0) :
      ∃ out, Path P ⟨pc + 1,u⟩ ⟨pc + 7,out⟩ (1 + 6 * j) ∧
        out trimmedWidth = (x.size : ℤ) ∧ hit m out := by
    induction j generalizing u with
    | zero =>
      have exit : step P ⟨pc + 1,u⟩ = some ⟨pc + 7,u⟩ := by
        rw [step,f1]
        simp [ANTLocal.IntRAM.read, comparison, width]
      have len := trimWidth_correct m a w 0 x valid value binary zeros (.inl rfl)
      refine ⟨u,by simpa only [Nat.zero_mul, Nat.add_zero] using path1 exit,?_,uFrame⟩
      simpa only [← len] using width
    | succ j ih =>
      have start : Path P ⟨pc + 1,u⟩ ⟨pc + 2,u⟩ 1 := by
        apply path1
        rw [step,f1]
        simp [ANTLocal.IntRAM.read, comparison, width]
        omega
      let v := Function.update u ptr ((a + j + 1 : ℕ) : ℤ)
      let z := Function.update v ptr ((a + j : ℕ) : ℤ)
      have getAddr : Path P ⟨pc + 2,u⟩ ⟨pc + 3,v⟩ 1 := by
        have base' : u scanRemainder = (a : ℤ) :=
          (uFrame _ (by decide) (by decide)).trans base
        apply path1
        rw [step,f2]
        simp [ANTLocal.IntRAM.read, address, arithmetic, width, base', v, add_assoc]
      have predAddr : Path P ⟨pc + 3,v⟩ ⟨pc + 4,z⟩ 1 := by
        apply path1
        rw [step,f3]
        simp [ANTLocal.IntRAM.read, address, arithmetic, z, v]
      have zFrame : hit m z := by
        intro i away one
        simpa only [z, v, Function.update_of_ne away] using uFrame i away one
      have payload : ANTLocal.IntRAM.read z (.indirect ptr) = some (m (a + j)) := by
        have addr : z ptr = ((a + j:ℕ):ℤ) := by simp [z]
        have index : ((a + j:ℕ):ℤ).toNat = a + j := by omega
        rw [ANTLocal.IntRAM.read, addr, if_pos (Int.natCast_nonneg _), index,
          zFrame _ (lo j) (hi j)]
      have before := path_trans (path_trans start getAddr) predAddr
      by_cases hz : m (a + j) = 0
      · have check : Path P ⟨pc + 4,z⟩ ⟨pc + 5,z⟩ 1 := by
          apply path1
          rw [step,f4]
          simp only [payload]
          simp [comparison, ANTLocal.IntRAM.read, hz]
        let q := Function.update z trimmedWidth (j : ℤ)
        have move : Path P ⟨pc + 5,z⟩ ⟨pc + 6,q⟩ 1 := by
          have zLen : z trimmedWidth = ((j + 1:ℕ):ℤ) := by simp [z,v,ptr,trimmedWidth,width]
          apply path1
          rw [step,f5]
          simp [ANTLocal.IntRAM.read, address, arithmetic, zLen, q]
        have loop : Path P ⟨pc + 6,q⟩ ⟨pc + 1,q⟩ 1 := by
          apply path1
          rw [step,f6]
          simp [ANTLocal.IntRAM.read, comparison]
        have qFrame : hit m q := by
          intro i off c
          simpa only [q, Function.update_of_ne c] using zFrame i off c
        have zeroNext (i : ℕ) (iw : i < w) (ji : j ≤ i) : m (a + i) = 0 := by
          by_cases eq : i = j
          · simpa [eq] using hz
          · exact zeros i iw (by omega)
        obtain ⟨out, leave, len, off⟩ := ih (by omega) q (by simp [q]) qFrame zeroNext
        refine ⟨out,?_,len,off⟩
        exact bound_mono (path_trans (path_trans (path_trans (path_trans before check) move) loop)
          leave) (by omega)
      · have check : Path P ⟨pc + 4,z⟩ ⟨pc + 7,z⟩ 1 := by
          apply path1
          rw [step,f4]
          simp only [payload]
          simp [comparison, ANTLocal.IntRAM.read, hz]
        have last : m (a + j) = 1 := (binary j (by omega)).resolve_left hz
        have len := trimWidth_correct m a w (j + 1) x valid value binary zeros
          (.inr (by simpa only [Nat.add_one_sub_one] using last))
        refine ⟨z,bound_mono (path_trans before check) (by omega),?_,zFrame⟩
        have measured : z trimmedWidth = ((j + 1:ℕ):ℤ) := by
          simp [z,v,ptr,trimmedWidth,width]
        exact measured.trans (congrArg (fun n : ℕ => (n : ℤ)) len)
  let st := Function.update m trimmedWidth (w : ℤ)
  have init : Path P ⟨pc,m⟩ ⟨pc + 1,st⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,spanOK,st]
  have initial : hit m st := by
    intro i _ ne
    simp only [st, Function.update_of_ne ne]
  obtain ⟨out,done,len,frame⟩ := tighten w le_rfl st (by simp [st]) initial
    (fun i hi ge => (False.elim (by omega)))
  exact ⟨out,bound_mono (path_trans init done) (by omega),len,frame⟩

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM TwoSquaresMachine.Timing

private theorem binary_words_injective (m n : Memory) (a b w : ℕ)
    (A : ∀ i < w, m (a + i) = 0 ∨ m (a + i) = 1) (B : ∀ i < w, n (b + i) = 0 ∨ n (b + i) = 1)
    (equal : wordValue m a w = wordValue n b w) :
    ∀ i < w, m (a + i) = n (b + i) := by
  induction w with
  | zero => omega
  | succ w ih =>
      have A' (i : ℕ) (hi : i < w) := A i (by omega)
      have B' (i : ℕ) (hi : i < w) := B i (by omega)
      have rA := digits_value_range m a w A'
      have rB := digits_value_range n b w B'
      rw [wordValue,wordValue] at equal
      have top : m (a + w) = n (b + w) := by
        rcases A w (by omega) with zero|one <;> rcases B w (by omega) with empty|full
        · rw [zero,empty]
        · rw [zero,full,mul_zero,mul_one] at equal
          omega
        · rw [one,empty,mul_zero,mul_one] at equal
          omega
        · rw [one,full]
      rw [top] at equal
      have low : wordValue m a w = wordValue n b w := by omega
      intro i hi
      by_cases same : i = w
      · simpa only [same] using top
      · exact ih A' B' low i (by omega)

/-- A binary RAM word that represents a natural number contains that number's
actual bits. This lets a computed remainder become the next input bank. -/
theorem wordValue_digits (m : Memory) (a w x : ℕ)
    (bits : ∀ i < w, m (a + i) = 0 ∨ m (a + i) = 1) (value : wordValue m a w = (x : ℤ)) :
    ∀ i < w, m (a + i) = (((x / 2 ^ i) % 2 : ℕ) : ℤ) := by
  let canonical : Memory := fun i => (((x / 2 ^ i) % 2 : ℕ) : ℤ)
  have binary (i : ℕ) (_ : i < w) : canonical (0 + i) = 0 ∨ canonical (0 + i) = 1 := by
    have h : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have cases : (x / 2 ^ i) % 2 = 0 ∨ (x / 2 ^ i) % 2 = 1 := by omega
    rcases cases with zero|one
    · exact .inl (by rw [Nat.zero_add]; change (↑(x / 2 ^ i % 2) : ℤ) = 0; rw [zero]; rfl)
    · exact .inr (by rw [Nat.zero_add]; change (↑(x / 2 ^ i % 2) : ℤ) = 1; rw [one]; rfl)
  have upper := (digits_value_range m a w bits).2
  rw [value] at upper
  have hx : x < 2^w := by exact_mod_cast upper
  have represented : wordValue canonical 0 w = (x : ℤ) := by
    rw [highPrefix_value canonical x 0 0 w (fun i _ => rfl),pow_zero,Nat.div_one,Nat.mod_eq_of_lt hx]
  intro i hi
  simpa [canonical] using binary_words_injective m canonical a 0 w bits binary
    (value.trans represented.symm) i hi

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

abbrev numeratorWidth := 40
abbrev divisorWidth := 41
abbrev rotationScratch := 42

def padInstructions : Program :=
  [.arithmetic .add (.direct scanRemainder) (.direct trimmedWidth) (.direct ptr),
   .arithmetic .add (.constant 0) (.constant 0) (.indirect ptr),
   .arithmetic .add (.direct ptr) (.constant 1) (.direct ptr),
   .arithmetic .add (.constant 0) (.constant 0) (.indirect ptr)]

/-- Install the two zero sentinels consumed when this result is reused as a
padded numerator bank. -/
def padRemainderBlock : Block := ⟨4, fun _ => padInstructions.map Instr.deterministic⟩

theorem padRemainder_run (P : Program) (pc a k : ℕ) (m : Memory)
    (loc : Occurs P pc padRemainderBlock) (big : 64 ≤ a)
    (base : m scanRemainder = (a : ℤ)) (width : m trimmedWidth = (k : ℤ)) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 4,out⟩ 4 ∧
      out (a + k) = 0 ∧ out (a + k + 1) = 0 ∧
      ∀ i, i ≠ ptr → i ≠ a + k → i ≠ a + k + 1 → out i = m i := by
  let u := Function.update m ptr ((a + k : ℕ) : ℤ)
  let v := Function.update u (a + k) 0
  let w := Function.update v ptr ((a + k + 1 : ℕ) : ℤ)
  let out := Function.update w (a + k + 1) 0
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct scanRemainder) (.direct trimmedWidth) (.direct ptr) :=
    loc ⟨0, by change 0 < 4; decide⟩
  have f1 : P.getD (pc + 1) .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.indirect ptr) :=
    loc ⟨1, by change 1 < 4; decide⟩
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct ptr) (.constant 1) (.direct ptr) :=
    loc ⟨2, by change 2 < 4; decide⟩
  have f3 : P.getD (pc + 3) .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.indirect ptr) :=
    loc ⟨3, by change 3 < 4; decide⟩
  have r0 : Path P ⟨pc,m⟩ ⟨pc + 1,u⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,base,width,u]
  have r1 : Path P ⟨pc + 1,u⟩ ⟨pc + 2,v⟩ 1 := by
    apply path1
    rw [step,f1]
    have ht : u ptr = ((a + k : ℕ) : ℤ) := by simp [u]
    have hn : (((a + k : ℕ) : ℤ).toNat) = a + k := by omega
    have atPtr : address u (.indirect ptr) = some (a + k) := by
      rw [address,ht,if_pos (Int.natCast_nonneg _),hn]
    simp [ANTLocal.IntRAM.read,arithmetic,atPtr,v]
  have ne : ptr ≠ a + k := by change 19 ≠ a + k; omega
  have r2 : Path P ⟨pc + 2,v⟩ ⟨pc + 3,w⟩ 1 := by
    apply path1
    rw [step,f2]
    simp [ANTLocal.IntRAM.read,address,arithmetic,u,v,w,Function.update_of_ne ne]
  have r3 : Path P ⟨pc + 3,w⟩ ⟨pc + 4,out⟩ 1 := by
    apply path1
    rw [step,f3]
    have ht : w ptr = ((a + k + 1 : ℕ) : ℤ) := by simp [w]
    have hn : (((a + k + 1 : ℕ) : ℤ).toNat) = a + k + 1 := by omega
    have atPtr : address w (.indirect ptr) = some (a + k + 1) := by
      rw [address,ht,if_pos (Int.natCast_nonneg _),hn]
    simp [ANTLocal.IntRAM.read,arithmetic,atPtr,out]
  refine ⟨out,path_trans (path_trans (path_trans r0 r1) r2) r3,?_,by simp [out],?_⟩
  · simp [out,w,v,Function.update_of_ne ne.symm,
      Function.update_of_ne (show a + k ≠ a + k + 1 by omega)]
  · intro i neP ne0 ne1
    simp only [out,w,v,u,Function.update_of_ne neP,Function.update_of_ne ne0,
      Function.update_of_ne ne1]

def rotateInstructions : Program :=
  [.arithmetic .add (.direct scanNumerator) (.constant 0) (.direct rotationScratch),
   .arithmetic .add (.direct scanDivisor) (.constant 0) (.direct scanNumerator),
   .arithmetic .add (.direct scanRemainder) (.constant 0) (.direct scanDivisor),
   .arithmetic .add (.direct rotationScratch) (.constant 0) (.direct scanRemainder),
   .arithmetic .add (.direct divisorWidth) (.constant 0) (.direct numeratorWidth),
   .arithmetic .add (.direct trimmedWidth) (.constant 0) (.direct divisorWidth)]

/-- Rotate distinct banks and their two active widths in constant time. -/
def rotateBanksBlock : Block := ⟨6, fun _ => rotateInstructions.map Instr.deterministic⟩

theorem rotateBanks_run (P : Program) (pc : ℕ) (m : Memory)
    (loc : Occurs P pc rotateBanksBlock) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 6,out⟩ 6 ∧
      out scanNumerator = m scanDivisor ∧ out scanDivisor = m scanRemainder ∧
      out scanRemainder = m scanNumerator ∧ out numeratorWidth = m divisorWidth ∧
      out divisorWidth = m trimmedWidth ∧
      ∀ i, i ≠ rotationScratch → i ≠ scanNumerator → i ≠ scanDivisor →
        i ≠ scanRemainder → i ≠ numeratorWidth → i ≠ divisorWidth → out i = m i := by
  let s0 := Function.update m rotationScratch (m scanNumerator)
  let s1 := Function.update s0 scanNumerator (m scanDivisor)
  let s2 := Function.update s1 scanDivisor (m scanRemainder)
  let s3 := Function.update s2 scanRemainder (m scanNumerator)
  let s4 := Function.update s3 numeratorWidth (m divisorWidth)
  let out := Function.update s4 divisorWidth (m trimmedWidth)
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct scanNumerator) (.constant 0) (.direct rotationScratch) :=
    loc ⟨0, by change 0 < 6; decide⟩
  have f1 : P.getD (pc + 1) .halt =
      .arithmetic .add (.direct scanDivisor) (.constant 0) (.direct scanNumerator) :=
    loc ⟨1, by change 1 < 6; decide⟩
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct scanRemainder) (.constant 0) (.direct scanDivisor) :=
    loc ⟨2, by change 2 < 6; decide⟩
  have f3 : P.getD (pc + 3) .halt =
      .arithmetic .add (.direct rotationScratch) (.constant 0) (.direct scanRemainder) :=
    loc ⟨3, by change 3 < 6; decide⟩
  have f4 : P.getD (pc + 4) .halt =
      .arithmetic .add (.direct divisorWidth) (.constant 0) (.direct numeratorWidth) :=
    loc ⟨4, by change 4 < 6; decide⟩
  have f5 : P.getD (pc + 5) .halt =
      .arithmetic .add (.direct trimmedWidth) (.constant 0) (.direct divisorWidth) :=
    loc ⟨5, by change 5 < 6; decide⟩
  have op (j src dst : ℕ) (x : ℤ) (s : Memory)
      (h : P.getD j .halt = .arithmetic .add (.direct src) (.constant 0) (.direct dst))
      (readSrc : s src = x) : Path P ⟨j,s⟩ ⟨j + 1,Function.update s dst x⟩ 1 := by
    apply path1
    rw [step,h]
    simp [ANTLocal.IntRAM.read,address,arithmetic,readSrc]
  have r0 : Path P ⟨pc,m⟩ ⟨pc + 1,s0⟩ 1 := op _ _ _ _ _ f0 rfl
  have r1 : Path P ⟨pc + 1,s0⟩ ⟨pc + 2,s1⟩ 1 := op _ _ _ _ _ f1
    (by simp [s0,rotationScratch,scanDivisor])
  have r2 : Path P ⟨pc + 2,s1⟩ ⟨pc + 3,s2⟩ 1 := op _ _ _ _ _ f2
    (by simp [s1,s0,scanNumerator,rotationScratch,scanRemainder])
  have r3 : Path P ⟨pc + 3,s2⟩ ⟨pc + 4,s3⟩ 1 := op _ _ _ _ _ f3
    (by simp [s2,s1,s0,rotationScratch,scanDivisor,scanNumerator])
  have r4 : Path P ⟨pc + 4,s3⟩ ⟨pc + 5,s4⟩ 1 := op _ _ _ _ _ f4
    (by simp [s3,s2,s1,s0,divisorWidth,scanRemainder,scanDivisor,scanNumerator,rotationScratch])
  have r5 : Path P ⟨pc + 5,s4⟩ ⟨pc + 6,out⟩ 1 := op _ _ _ _ _ f5
    (by simp [s4,s3,s2,s1,s0,trimmedWidth,numeratorWidth,scanRemainder,scanDivisor,
      scanNumerator,rotationScratch])
  refine ⟨out,path_trans (path_trans (path_trans (path_trans (path_trans r0 r1) r2) r3) r4)
    r5,?_,?_,?_,?_,by simp [out],?_⟩
  · simp [out,s4,s3,s2,s1,scanNumerator,divisorWidth,numeratorWidth,scanRemainder,scanDivisor]
  · simp [out,s4,s3,s2,scanDivisor,divisorWidth,numeratorWidth,scanRemainder]
  · simp [out,s4,s3,scanRemainder,divisorWidth,numeratorWidth]
  · simp [out,s4,numeratorWidth,divisorWidth]
  · intro i hs ha hb hr hn hd
    simp only [out,s4,s3,s2,s1,s0,Function.update_of_ne hs,Function.update_of_ne ha,
      Function.update_of_ne hb,Function.update_of_ne hr,Function.update_of_ne hn,
      Function.update_of_ne hd]

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

/-- Fixed bank capacity, independent of the active Euclidean widths. -/
structure TripleBanks (a b u L : ℕ) : Prop where
  remBase : 64 ≤ a
  divBase : 64 ≤ b
  numBase : 64 ≤ u
  remDiv : a + L ≤ b ∨ b + L ≤ a
  remNum : a + L ≤ u ∨ u + L ≤ a
  divNum : b + L ≤ u ∨ u + L ≤ b

def PaddedBits (m : Memory) (a x : ℕ) : Prop :=
  ∀ i < x.size + 2, m (a + i) = (((x / 2 ^ i) % 2 : ℕ) : ℤ)

structure RoundReady (m : Memory) (a b u x d : ℕ) : Prop where
  remPtr : m scanRemainder = (a:ℤ)
  divPtr : m scanDivisor = (b:ℤ)
  numPtr : m scanNumerator = (u:ℤ)
  numWidth : m numeratorWidth = (x.size:ℤ)
  divWidth : m divisorWidth = (d.size:ℤ)
  numerator : PaddedBits m u x
  divisor : PaddedBits m b d

def widthSetup : Program :=
  [.arithmetic .add (.direct divisorWidth) (.constant 1) (.direct scanWidth),
   .arithmetic .sub (.direct numeratorWidth) (.direct divisorWidth) (.direct scanCursor),
   .arithmetic .add (.direct scanCursor) (.constant 1) (.direct scanCursor)]

def widthSetupBlock : Block := ⟨3, fun _ => widthSetup.map Instr.deterministic⟩

private theorem widthSetup_run (P : Program) (pc x d : ℕ) (m : Memory)
    (loc : Occurs P pc widthSetupBlock) (order : d ≤ x)
    (num : m numeratorWidth = (x.size:ℤ)) (divi : m divisorWidth = (d.size:ℤ)) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 3,out⟩ 3 ∧
      out scanWidth = ((d.size + 1:ℕ):ℤ) ∧ out scanCursor = ((x.size-d.size + 1:ℕ):ℤ) ∧
      ∀ i, i ≠ scanWidth → i ≠ scanCursor → out i = m i := by
  let s := Function.update m scanWidth ((d.size + 1:ℕ):ℤ)
  let v := Function.update s scanCursor ((x.size-d.size:ℕ):ℤ)
  let out := Function.update v scanCursor ((x.size-d.size + 1:ℕ):ℤ)
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct divisorWidth) (.constant 1) (.direct scanWidth) :=
    loc ⟨0,by change 0 < 3;decide⟩
  have f1 : P.getD (pc + 1) .halt =
      .arithmetic .sub (.direct numeratorWidth) (.direct divisorWidth) (.direct scanCursor) :=
    loc ⟨1,by change 1 < 3;decide⟩
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct scanCursor) (.constant 1) (.direct scanCursor) :=
    loc ⟨2,by change 2 < 3;decide⟩
  have r0 : Path P ⟨pc,m⟩ ⟨pc + 1,s⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,divi,s]
  have r1 : Path P ⟨pc + 1,s⟩ ⟨pc + 2,v⟩ 1 := by
    have sizeOrder := Nat.size_le_size order
    apply path1
    rw [step,f1]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s,v,scanWidth,numeratorWidth,divisorWidth,
      num,divi,Int.natCast_sub sizeOrder]
  have r2 : Path P ⟨pc + 2,v⟩ ⟨pc + 3,out⟩ 1 := by
    apply path1
    rw [step,f2]
    simp [ANTLocal.IntRAM.read,address,arithmetic,out,v]
  refine ⟨out,path_trans (path_trans r0 r1) r2,?_,by simp [out],?_⟩
  · simp [out,v,s,scanCursor,scanWidth]
  · intro i h1 h2
    simp only [out,v,s,Function.update_of_ne h1,Function.update_of_ne h2]

structure RoundPlacement (P : Program) (pc : ℕ) : Prop where
  setup : Occurs P pc widthSetupBlock
  divide : Occurs P (pc + 3) adaptiveRemainderBlock
  trim : Occurs P (pc + 63) trimBlock
  pad : Occurs P (pc + 70) padRemainderBlock
  rotate : Occurs P (pc + 74) rotateBanksBlock

private theorem high_digit_zero {z i : ℕ} (j : z.size ≤ i) :
    (((z / 2 ^ i) % 2 : ℕ) : ℤ) = 0 := by
  have top : z < 2^i := (Nat.lt_size_self z).trans_le (Nat.pow_le_pow_right (by decide) j)
  simp [Nat.div_eq_of_lt top]

set_option maxHeartbeats 1700000 in
/-- One complete physical replacement of (x,d) by (d,x%d). The next
round receives the same live invariant, with no reallocation or copy. -/
theorem adaptiveRound_run (P : Program) (pc a b u L x d : ℕ) (m : Memory)
    (placed : RoundPlacement P pc) (banks : TripleBanks a b u L)
    (ready : RoundReady m a b u x d) (positive : 0 < d) (order : d ≤ x)
    (capacity : x.size + 2 ≤ L) :
    let t := x.size-d.size + 1
    let w := d.size + 1
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 80,out⟩ (20 + 13 * w + t * (20 + 32 * w)) ∧
      RoundReady out u a b d (x%d) ∧ TripleBanks u a b L ∧
      (∀ k, 64 ≤ k → (k < a ∨ a + L ≤ k) → out k = m k) := by
  let t := x.size-d.size + 1
  let w := d.size + 1
  let z := x%d
  have dex : d.size ≤ x.size := Nat.size_le_size order
  have zx : z.size ≤ d.size := Nat.size_le_size (Nat.mod_lt x positive).le
  have extent : t + w = x.size + 2 := by dsimp [t,w]; omega
  have capW : w ≤ L := by dsimp [w]; omega
  have capZ : z.size + 2 ≤ L := by omega
  have aBig := banks.remBase
  have bBig := banks.divBase
  have uBig := banks.numBase
  have scanGeom : ScanBanks a b u w (t + w) := by
    refine ⟨aBig,bBig,uBig,?_,?_⟩
    · rcases banks.remDiv with first|last
      · exact .inl (by omega)
      · exact .inr (by omega)
    · rcases banks.remNum with first|last
      · exact .inl (by omega)
      · exact .inr (by omega)
  obtain ⟨mid,setup,midW,midT,setupFrame⟩ :=
    widthSetup_run P pc x d m placed.setup order ready.numWidth ready.divWidth
  have keep (k : ℕ) (h : 64 ≤ k) : mid k = m k := setupFrame _ (by change k ≠ 35;omega)
    (by change k ≠ 37;omega)
  have numDigits (i : ℕ) (hi : i < t + w) : mid (u + i) = (((x/2^i)%2:ℕ):ℤ) := by
    exact (keep _ (by omega)).trans (ready.numerator i (by omega))
  have divDigits (i : ℕ) (hi : i < w) : mid (b + i) = (((d/2^i)%2:ℕ):ℤ) := by
    exact (keep _ (by omega)).trans (ready.divisor i (by dsimp [w] at hi;omega))
  have divBins (i : ℕ) (hi : i < w) : mid (b + i) = 0 ∨ mid (b + i) = 1 := by
    rw [divDigits i hi]
    have bound : (d/2^i)%2 < 2 := Nat.mod_lt _ (by decide)
    have hv : (d/2^i)%2 = 0 ∨ (d/2^i)%2 = 1 := by omega
    rcases hv with hz | ho
    · exact .inl (congrArg (fun n : ℕ => (n : ℤ)) hz)
    · exact .inr (congrArg (fun n : ℕ => (n : ℤ)) ho)
  have divisorValue : wordValue mid b w = (d:ℤ) := by
    have little : d < 2^w := (Nat.lt_size_self d).trans_le (Nat.pow_le_pow_right (by decide)
      (by dsimp [w];omega))
    rw [highPrefix_value mid d b 0 w (fun i hi => by simpa using divDigits i hi),
      pow_zero,Nat.div_one,Nat.mod_eq_of_lt little]
  have init : SeedReady mid a b u w t x d :=
    ⟨(setupFrame _ (by decide) (by decide)).trans ready.remPtr,
     (setupFrame _ (by decide) (by decide)).trans ready.divPtr,
     (setupFrame _ (by decide) (by decide)).trans ready.numPtr,
     midW,midT,divBins,divisorValue,numDigits⟩
  have reduced : x/2^t < d := skipped_prefix x d positive order
  have fits : 2 * (d:ℤ) ≤ 2^w := by simpa only [w,width_of_pos positive] using divisor_fits_column d
  obtain ⟨r,divided,rValue,rState,dFrame⟩ :=
    adaptiveRemainder_run P (pc + 3) a b u w t x d mid placed.divide scanGeom init reduced fits
  obtain ⟨s,trimmed,trimWidth,tFrame⟩ :=
    trimBlock_run P (pc + 63) a w z r placed.trim aBig rState.remPtr rState.activeWidth
      rValue rState.remBinary
  have sBase : s scanRemainder = (a:ℤ) := (tFrame _ (by decide) (by decide)).trans rState.remPtr
  obtain ⟨p,padded,pad0,pad1,pFrame⟩ :=
    padRemainder_run P (pc + 70) a z.size s placed.pad aBig sBase trimWidth
  obtain ⟨out,rotated,nextU,nextB,nextA,nextX,nextD,rotFrame⟩ :=
    rotateBanks_run P (pc + 74) p placed.rotate
  have pc0 : 32 < a := by omega
  have fixedR (k : ℕ) (lo : 32 ≤ k) (dg : k ≠ scanDigit) (cu : k ≠ scanCursor)
      (se : k ≠ scanSeed) (gl : k < a ∨ a + w ≤ k) (tw : k ≠ trimmedWidth)
      (width : k ≠ scanWidth) (b0 : k ≠ a + z.size) (b1 : k ≠ a + z.size + 1) : p k = m k := by
    have np : k ≠ ptr := by change k ≠ 19;omega
    exact (pFrame _ np b0 b1).trans ((tFrame _ np tw).trans
      ((dFrame _ lo dg cu se gl).trans (setupFrame _ width cu)))
  have highFrame (k : ℕ) (hk : 64 ≤ k) (away : k < a ∨ a + L ≤ k) : out k = m k := by
    have away' : k < a ∨ a + w ≤ k := by omega
    have prev : p k = m k := fixedR k (by omega) (by change k ≠ 36;omega)
      (by change k ≠ 37;omega) (by change k ≠ 38;omega) away' (by change k ≠ 39;omega)
      (by change k ≠ 35;omega) (by omega) (by omega)
    apply Eq.trans _ prev
    exact rotFrame k (by change k ≠ 42; omega) (by change k ≠ 34; omega)
      (by change k ≠ 33; omega) (by change k ≠ 32; omega) (by change k ≠ 40; omega)
      (by change k ≠ 41; omega)
  have pReg (k : ℕ) (hk : 32 ≤ k) (large : k < 48) (tr : k ≠ trimmedWidth) (dg : k ≠ scanDigit)
      (cu : k ≠ scanCursor) (se : k ≠ scanSeed) (wi : k ≠ scanWidth) : p k = m k :=
    fixedR k hk dg cu se (.inl (by omega)) tr wi (by omega) (by omega)
  have keepNumeric (k : ℕ) (hk : 64 ≤ k) : out k = p k := by
    exact rotFrame k (by change k ≠ 42; omega) (by change k ≠ 34; omega)
      (by change k ≠ 33; omega) (by change k ≠ 32; omega) (by change k ≠ 40; omega)
      (by change k ≠ 41; omega)
  have bitsZ : PaddedBits out a z := by
    intro i hi
    rw [keepNumeric _ (by omega)]
    by_cases small : i < z.size
    · have payload := wordValue_digits r a w z rState.remBinary rValue i (by dsimp [w];omega)
      exact (pFrame _ (by change a + i ≠ 19;omega) (by omega) (by omega)).trans
        ((tFrame _ (by change a + i ≠ 19;omega) (by change a + i ≠ 39;omega)).trans payload)
    · have clear := high_digit_zero (z:=z) (by omega : z.size ≤ i)
      rw [clear]
      by_cases i0 : i = z.size
      · simpa only [i0] using pad0
      · have i1 : i = z.size + 1 := by omega
        simpa only [i1,Nat.add_assoc] using pad1
  have bitsD : PaddedBits out b d := by
    intro i hi
    have dn : b + i < a ∨ a + L ≤ b + i := by
      rcases banks.remDiv with first|last
      · exact .inr (by omega)
      · exact .inl (by omega)
    exact (highFrame _ (by omega) dn).trans (ready.divisor i hi)
  have bitsK : p trimmedWidth = (z.size:ℤ) :=
    (pFrame _ (by decide) (by change 39 ≠ a + z.size;omega)
      (by change 39 ≠ a + z.size + 1;omega)).trans trimWidth
  refine ⟨out,?_,⟨?_,?_,?_,?_,nextD.trans bitsK,bitsD,bitsZ⟩,
    ⟨uBig,aBig,bBig,banks.remNum.symm,banks.divNum.symm,banks.remDiv⟩,highFrame⟩
  · have total := path_trans (path_trans (path_trans (path_trans setup divided) trimmed) padded) rotated
    exact bound_mono total (by change _ ≤ 20 + 13*w + t*(20+32*w); omega)
  · exact nextA.trans ((pReg _ (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide) (by decide)).trans ready.numPtr)
  · exact nextB.trans ((pReg _ (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide) (by decide)).trans ready.remPtr)
  · exact nextU.trans ((pReg _ (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide) (by decide)).trans ready.divPtr)
  · exact nextX.trans ((pReg _ (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide) (by decide)).trans ready.divWidth)

end ANT.Ch4.AdaptiveDivision
end


@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def adaptiveRoundBlock : Block :=
  seq widthSetupBlock (seq adaptiveRemainderBlock
    (seq trimBlock (seq padRemainderBlock rotateBanksBlock)))

private theorem seqLeft {P : Program} {pc : ℕ} {a b : Block}
    (h : Occurs P pc (seq a b)) (len : (deterministicCode (a.emit pc)).length = a.length) :
    Occurs P pc a := by
  intro i
  have e := h ⟨i.val,by change i.val < a.length + b.length; have := i.isLt; omega⟩
  change P.getD (pc + i.val) .halt =
    (deterministicCode ((seq a b).emit pc)).getD i.val .halt at e
  rw [show deterministicCode ((seq a b).emit pc) =
      deterministicCode (a.emit pc) ++ deterministicCode (b.emit (pc + a.length)) by
       simp [seq, deterministicCode, List.map_append], getD_before _ _ _ _ (by rw [len]; exact i.isLt)] at e
  exact e

private theorem seqRight {P : Program} {pc : ℕ} {a b : Block}
    (h : Occurs P pc (seq a b)) (len : (deterministicCode (a.emit pc)).length = a.length) :
    Occurs P (pc + a.length) b := by
  intro i
  have e := h ⟨a.length + i.val,by change a.length + i.val < a.length + b.length; have := i.isLt; omega⟩
  change P.getD (pc + (a.length + i.val)) .halt =
    (deterministicCode ((seq a b).emit pc)).getD (a.length + i.val) .halt at e
  rw [show deterministicCode ((seq a b).emit pc) =
      deterministicCode (a.emit pc) ++ deterministicCode (b.emit (pc + a.length)) by
       simp [seq, deterministicCode, List.map_append],getD_after _ _ _ _ (by rw [len];omega),
       len,Nat.add_sub_cancel_left] at e
  simpa only [Nat.add_assoc] using e

set_option maxHeartbeats 900000 in
theorem adaptiveRound_placement {P : Program} {pc : ℕ} (h : Occurs P pc adaptiveRoundBlock) :
    RoundPlacement P pc := by
  change Occurs P pc (seq widthSetupBlock (seq adaptiveRemainderBlock
    (seq trimBlock (seq padRemainderBlock rotateBanksBlock)))) at h
  have divi := seqRight h rfl
  have trim := seqRight divi rfl
  have pad := seqRight trim rfl
  have rot := seqRight pad rfl
  have atTrim : Occurs P (pc + 3 + 60) trimBlock := seqLeft trim rfl
  have atPad : Occurs P (pc + 3 + 60 + 7) padRemainderBlock := seqLeft pad rfl
  have atRot : Occurs P (pc + 3 + 60 + 7 + 4) rotateBanksBlock := rot
  rw [show pc + 3 + 60 = pc + 63 by omega] at atTrim
  rw [show pc + 3 + 60 + 7 = pc + 70 by omega] at atPad
  rw [show pc + 3 + 60 + 7 + 4 = pc + 74 by omega] at atRot
  exact ⟨seqLeft h rfl,seqLeft divi rfl,atTrim,atPad,atRot⟩

/-- A single tape repeats the restoring division cycle until the active
divisor's canonical width is zero. -/
def adaptiveLoopBlock : Block :=
  loopUntil .eq (.direct divisorWidth) (.constant 0) adaptiveRoundBlock

set_option maxHeartbeats 1250000 in
-- Resolve the composed tape length once before opening the branch.
private theorem adaptiveLoopBody {P : Program} {pc : ℕ} (h : Occurs P pc adaptiveLoopBlock) :
    Occurs P (pc + 1) adaptiveRoundBlock := by
  intro i
  have e := h ⟨1 + i.val,by change 1 + i.val < 82; have : i.val < 80 := i.isLt;omega⟩
  change P.getD (pc + (1 + i.val)) .halt =
    (deterministicCode (adaptiveLoopBlock.emit pc)).getD (1 + i.val) .halt at e
  rw [show deterministicCode (adaptiveLoopBlock.emit pc) =
      .branch .eq (.direct divisorWidth) (.constant 0) (pc + 82) ::
        (deterministicCode (adaptiveRoundBlock.emit (pc + 1)) ++
          [.branch .eq (.constant 0) (.constant 0) pc]) by
       simp [adaptiveLoopBlock, loopUntil, deterministicCode, List.map_append, jump,
         adaptiveRoundBlock, seq, widthSetupBlock, adaptiveRemainderBlock, trimBlock,
         padRemainderBlock, rotateBanksBlock]] at e
  rw [Nat.add_comm 1 i.val] at e
  change P.getD (pc + (i.val + 1)) .halt =
    (deterministicCode (adaptiveRoundBlock.emit (pc + 1)) ++
        [Instruction.branch .eq (.constant 0) (.constant 0) pc]).getD i.val .halt at e
  have tapeLen : (deterministicCode (adaptiveRoundBlock.emit (pc+1))).length = 80 := rfl
  have inTape : i.val < (deterministicCode (adaptiveRoundBlock.emit (pc+1))).length := by
    rw [tapeLen]
    exact i.isLt
  rw [getD_before _ _ _ _ inTape] at e
  rw [show pc + (i.val + 1) = pc + 1 + i.val by omega] at e
  exact e

def actualRoundClock (x d : ℕ) : ℕ :=
  let w := d.size + 1
  let t := x.size-d.size + 1
  22 + 13 * w + t * (20 + 32 * w)

set_option maxHeartbeats 1300000 in
/-- Each real machine round has two additional control instructions. -/
theorem adaptiveLoopCycle (P : Program) (pc a b u L x d : ℕ) (m : Memory)
    (loc : Occurs P pc adaptiveLoopBlock) (banks : TripleBanks a b u L)
    (ready : RoundReady m a b u x d) (positive : 0 < d) (order : d ≤ x)
    (capacity : x.size + 2 ≤ L) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc,out⟩ (actualRoundClock x d) ∧
      RoundReady out u a b d (x%d) ∧ TripleBanks u a b L := by
  have f0 : P.getD pc .halt = .branch .eq (.direct divisorWidth) (.constant 0) (pc + 82) :=
    loc ⟨0,by change 0 < 82;decide⟩
  have f1 : P.getD (pc + 81) .halt = .branch .eq (.constant 0) (.constant 0) pc :=
    loc ⟨81,by change 81 < 82;decide⟩
  have enter : Path P ⟨pc,m⟩ ⟨pc + 1,m⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,comparison,ready.divWidth,(Nat.size_pos.mpr positive).ne']
  obtain ⟨out,body,inv,bnk,_⟩ := adaptiveRound_run P (pc + 1) a b u L x d m
    (adaptiveRound_placement (adaptiveLoopBody loc)) banks ready positive order capacity
  have rear : Path P ⟨pc + 1 + 80,out⟩ ⟨pc,out⟩ 1 := by
    apply path1
    rw [step,show pc + 1 + 80 = pc + 81 by omega,f1]
    simp [ANTLocal.IntRAM.read,comparison]
  refine ⟨out, bound_mono (path_trans (path_trans enter body) rear) ?_, inv,bnk⟩
  dsimp [actualRoundClock]
  omega

def euclidMachineClock (x d : ℕ) : ℕ :=
  if h : d = 0 then 1
  else actualRoundClock x d + euclidMachineClock d (x%d)
termination_by d
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- The same deterministic tape repeatedly updates the banks. It reaches the
original gcd in the numerator bank and the divisor bank represents zero. -/
theorem adaptiveLoop_run (P : Program) (pc a b u L x d : ℕ) (m : Memory)
    (loc : Occurs P pc adaptiveLoopBlock) (banks : TripleBanks a b u L)
    (ready : RoundReady m a b u x d) (order : d ≤ x) (capacity : x.size + 2 ≤ L) :
    ∃ out a' b' u', Path P ⟨pc,m⟩ ⟨pc + 82,out⟩ (euclidMachineClock x d) ∧
      RoundReady out a' b' u' (Nat.gcd x d) 0 ∧ TripleBanks a' b' u' L := by
  induction d using Nat.strong_induction_on generalizing a b u x m with
  | h d ih =>
    by_cases hz : d = 0
    · subst d
      have f0 : P.getD pc .halt = .branch .eq (.direct divisorWidth) (.constant 0) (pc + 82) :=
        loc ⟨0,by change 0 < 82;decide⟩
      have done : Path P ⟨pc,m⟩ ⟨pc + 82,m⟩ 1 := by
        apply path1
        rw [step,f0]
        simp [ANTLocal.IntRAM.read,comparison,ready.divWidth,Nat.size_zero]
      rw [euclidMachineClock,dif_pos rfl,Nat.gcd_zero_right]
      exact ⟨m,a,b,u,done,ready,banks⟩
    · have pos := Nat.pos_of_ne_zero hz
      have smaller := Nat.mod_lt x pos
      obtain ⟨mid,first,midReady,midBanks⟩ :=
        adaptiveLoopCycle P pc a b u L x d m loc banks ready pos order capacity
      obtain ⟨out,a',b',u',last,output,finalBanks⟩ := ih (x%d) smaller u a b d mid midBanks
        midReady smaller.le (by have hd := Nat.size_le_size order;omega)
      have eq : Nat.gcd d (x%d) = Nat.gcd x d := by rw [Nat.gcd_comm d,←Nat.gcd_rec,Nat.gcd_comm d x]
      rw [euclidMachineClock,dif_neg hz]
      exact ⟨out,a',b',u',path_trans first last,eq ▸ output,finalBanks⟩

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal ANTLocal.IntRAM

private theorem restoration_sums_succ (x d : ℕ) (nz : d ≠ 0) :
    euclidRestoringColumns x d =
      bitLength (d : ℤ) * (bitLength (x : ℤ) - bitLength (d : ℤ) + 1) +
        euclidRestoringColumns d (x%d) := by
  let F (r : Euclid.Row) := Euclid.Row.mk r.r r.t (r.s - (x/d:ℕ) * r.t)
  have formula : Euclid.trace x d = ⟨x,1,0⟩ :: (Euclid.trace d (x%d)).map F := by
    rw [Euclid.trace,dif_neg nz]
  have shift (k : ℕ) : Euclid.r x d (k + 1) = Euclid.r d (x%d) k := by
    change (((Euclid.trace x d).getD (k + 1) ⟨0,0,0⟩).r) = _
    rw [formula]
    change (((Euclid.trace d (x%d)).map F).getD k ⟨0,0,0⟩).r =
      ((Euclid.trace d (x%d)).getD k ⟨0,0,0⟩).r
    have zero : F ⟨0,0,0⟩ = ⟨0,0,0⟩ := by simp [F]
    have h := List.getD_map (l := Euclid.trace d (x%d)) (n := k) (d := (⟨0,0,0⟩ : Euclid.Row)) F
    rw [zero] at h
    have projected := congrArg Euclid.Row.r h
    exact projected
  have r0 : Euclid.r x d 0 = x := by simp [Euclid.r,Euclid.row,formula]
  have before : Euclid.r d (x%d) 0 = d := by
    unfold Euclid.r Euclid.row
    rw [Euclid.trace]
    split <;> rfl
  have divs : Euclid.divisions x d = Euclid.divisions d (x%d) + 1 := by
    have more := trace_length_min d (x%d)
    unfold Euclid.divisions
    rw [formula,List.length_cons,List.length_map]
    omega
  have lenCons (n : ℕ) : List.range (n+1) = 0 :: (List.range n).map (·+1) :=
    List.range_succ_eq_map
  simp only [euclidRestoringColumns,divs,lenCons,List.map_cons,List.sum_cons,r0,shift,before,
    List.map_map]
  congr
  funext j
  simp only [Function.comp_apply, shift]

/-- Bound the executable loop by the source's sum of rectangular restoring
division work, charging both directions of the guard and all bank overhead. -/
theorem actualRoundClock_le (x d : ℕ) (positive : 0 < d) (order : d ≤ x) :
    actualRoundClock x d ≤
      132 * (bitLength (d:ℤ) * (bitLength (x:ℤ)-bitLength (d:ℤ) + 1)) := by
  let b := d.size
  let t := x.size-d.size + 1
  have bPos : 1 ≤ b := Nat.size_pos.mpr positive
  have tPos : 1 ≤ t := by dsimp [t];omega
  have tb : t ≤ b * t := by
    have h := Nat.mul_le_mul_right t bPos
    simpa using h
  have bt : b ≤ b * t := by
    have h := Nat.mul_le_mul_left b tPos
    simpa using h
  have one : 1 ≤ b * t := tPos.trans tb
  simp only [actualRoundClock,width_of_pos positive,width_of_pos (positive.trans_le order)]
  change 22 + 13 * (b + 1) + t * (20 + 32 * (b + 1)) ≤ 132 * (b * t)
  rw [show 22 + 13 * (b + 1) + t * (20 + 32 * (b + 1)) = 35 + 13 * b + 52 * t + 32 * (b * t) by ring]
  omega

theorem euclidMachineClock_trace (x d : ℕ) (order : d ≤ x) :
    euclidMachineClock x d ≤ 1 + 132 * euclidRestoringColumns x d := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases hz : d = 0
    · subst d
      simp [euclidMachineClock,euclidRestoringColumns,Euclid.divisions,Euclid.trace]
    · have hp := Nat.pos_of_ne_zero hz
      have smaller := Nat.mod_lt x hp
      have next := ih (x%d) smaller d smaller.le
      have now := actualRoundClock_le x d hp order
      rw [euclidMachineClock,dif_neg hz,restoration_sums_succ x d hz,Nat.mul_add]
      omega

theorem euclidMachineClock_le (x d : ℕ) (order : d ≤ x) :
    euclidMachineClock x d ≤ 1 + 792 * bitLength x * bitLength d := by
  have cap := Nat.mul_le_mul_left 132 (euclid_restoring_columns_le x d order)
  exact (euclidMachineClock_trace x d order).trans (Nat.add_le_add_left
    (cap.trans_eq (by ring)) 1)

end ANT.Ch4.AdaptiveDivision
end


@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def packedGcdProgram : Program := deterministicCode (adaptiveLoopBlock.emit 0) ++ [.halt]

set_option maxHeartbeats 550000 in
theorem packedLoopPlaced : Occurs packedGcdProgram 0 adaptiveLoopBlock := by
  intro i
  change (deterministicCode (adaptiveLoopBlock.emit 0) ++ [Instruction.halt]).getD (0+i.val) .halt =
    (deterministicCode (adaptiveLoopBlock.emit 0)).getD i.val .halt
  have tapeLen : (deterministicCode (adaptiveLoopBlock.emit 0)).length = 82 := rfl
  have inTape : i.val < (deterministicCode (adaptiveLoopBlock.emit 0)).length := by
    rw [tapeLen]
    exact i.isLt
  rw [Nat.zero_add, getD_before _ _ _ _ inTape]

set_option maxHeartbeats 550000 in
/-- A fixed deterministic program, on its padded binary work banks,
halts with the gcd and has the proved input-width product time bound. -/
theorem packedGcdProgram_run (m : Memory) (a b u L x d : ℕ)
    (banks : TripleBanks a b u L) (ready : RoundReady m a b u x d)
    (order : d ≤ x) (capacity : x.size + 2 ≤ L) :
    ∃ out a' b' u' fuel, fuel ≤ 1+792*bitLength x*bitLength d ∧
      run packedGcdProgram ⟨0,m⟩ fuel = some ⟨82,out⟩ ∧
      packedGcdProgram.getD 82 .halt = .halt ∧
      RoundReady out a' b' u' (Nat.gcd x d) 0 ∧ TripleBanks a' b' u' L := by
  obtain ⟨out,a',b',u',path,ready',banks'⟩ :=
    adaptiveLoop_run packedGcdProgram 0 a b u L x d m packedLoopPlaced banks ready order capacity
  obtain ⟨fuel,bound,execution⟩ := path
  exact ⟨out,a',b',u',fuel,bound.trans (euclidMachineClock_le x d order),execution,
    rfl,ready',banks'⟩

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision
open ANTLocal.IntRAM

private theorem natDigit_at (x i : ℕ) :
    (Nat.digits 2 x).getD i 0 = (x / 2 ^ i) % 2 := by
  induction x using Nat.strong_induction_on generalizing i with
  | h x ih =>
    by_cases zero : x = 0
    · subst x
      simp
    · have positive := Nat.pos_of_ne_zero zero
      have low := Nat.div_lt_self positive (by decide : 1 < 2)
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) zero]
      cases i with
      | zero => simp
      | succ k =>
        have next := ih (x/2) low k
        have ex : x / 2 / 2^k = x / 2^(k+1) := by
          rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]
        simpa only [List.getD_cons_succ,ex] using next

/-- The canonical encoded digit is the same digit that the restoring
division reads. This equality includes the implicit padded digits. -/
theorem binaryDigits_at (x i : ℕ) : (binaryDigits x).getD i 0 = (x / 2 ^ i) % 2 := by
  by_cases zero : x = 0
  · subst x
    cases i <;> simp [binaryDigits]
  · simpa [binaryDigits,zero] using natDigit_at x i

theorem binaryDigits_width (x : ℕ) : (binaryDigits x).length = max 1 x.size := by
  by_cases hz : x = 0
  · simp [binaryDigits,hz]
  have hn : 0 < x := Nat.pos_of_ne_zero hz
  rw [binaryDigits,if_neg hz,max_eq_right (Nat.size_pos.mpr hn)]
  apply Nat.le_antisymm
  · by_contra! hg
    have hle : (2:ℕ)^(x.size+1) ≤ 2^(Nat.digits 2 x).length :=
      Nat.pow_le_pow_right (by decide) hg
    have := Nat.base_pow_length_digits_le 2 x (by decide) hz
    have := Nat.lt_size_self x
    rw [pow_succ] at hle
    omega
  · exact Nat.size_le.mpr (Nat.lt_base_pow_length_digits (by decide))

end ANT.Ch4.AdaptiveDivision
end


@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open TwoSquaresMachine.BankLayout (relocated_generator)

/-- Information left by the existing input relocation for the positive
divisor path. The numerator and divisor are already in disjoint banks;
only their end sentinels and register descriptors need to be installed. -/
structure RelocatedPair (m : Memory) (x d : ℕ) : Prop where
  numWidth : m 258 = (x.size : ℤ)
  divWidth : m (260 + x.size) = (d.size : ℤ)
  numerator : ∀ i < x.size, m (259 + i) = (((x / 2^i) % 2 : ℕ) : ℤ)
  divisor : ∀ i < d.size, m (261 + x.size + i) = (((d / 2^i) % 2 : ℕ) : ℤ)
  numSentinel : m (259 + x.size) = 0

theorem relocatedPair_inputs (x d : ℕ) (positive : 0 < d) (order : d ≤ x) (m : Memory)
    (copy : ∀ j, 2 ≤ j → j < (serialize [(x:ℤ),(d:ℤ)]).length →
      m (j + 256) = inputMemory [(x:ℤ),(d:ℤ)] j) : RelocatedPair m x d := by
  have posX : 0 < x := positive.trans_le order
  have lenX : (binaryDigits x).length = x.size :=
    (binaryDigits_width x).trans (max_eq_right (Nat.size_pos.mpr posX))
  have lenD : (binaryDigits d).length = d.size :=
    (binaryDigits_width d).trans (max_eq_right (Nat.size_pos.mpr positive))
  have code : serialize [(x:ℤ),(d:ℤ)] =
    [2,0,(x.size:ℤ)] ++ (binaryDigits x).map Int.ofNat ++ [0,(d.size:ℤ)] ++
      (binaryDigits d).map Int.ofNat := by
    simp [serialize, serializeInteger, lenX, lenD, List.append_assoc]
  have he : (serialize [(x:ℤ),(d:ℤ)]).length = x.size + d.size + 5 := by
    rw [code]
    simp [lenX,lenD]
    omega
  obtain ⟨head,last⟩ := relocated_generator (x:ℤ) (d:ℤ) m copy
  simp only [Int.natAbs_natCast,lenX,lenD] at head last
  refine ⟨?_,head,?_,?_,?_⟩
  · have recvd := copy 2 (by decide) (by omega)
    rw [show 2 + 256 = 258 by decide,inputMemory,code] at recvd
    exact recvd
  · intro i hi
    have recvd := copy (3 + i) (by omega) (by omega)
    rw [show 3 + i + 256 = 259 + i by omega,inputMemory,code] at recvd
    rw [recvd]
    have inside : 3 + i <
        ([2,0,(x.size:ℤ)] ++ (binaryDigits x).map Int.ofNat : List ℤ).length := by
      simp [lenX]
      omega
    have inside' : 3 + i <
        (([2,0,(x.size:ℤ)] ++ (binaryDigits x).map Int.ofNat) ++ [0,(d.size:ℤ)] : List ℤ).length :=
      inside.trans_le (by simp)
    rw [getD_before _ _ _ _ inside',getD_before _ _ _ _ inside,
      getD_after _ _ _ _ (by simp),
      show ([2,0,(x.size:ℤ)] : List ℤ).length = 3 by rfl,Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (by simpa [lenX]),
      Option.map_some,Option.getD_some,←List.getD_eq_getElem _ _ (by simpa [lenX]),binaryDigits_at]
    rfl
  · intro i hi
    rw [last i hi,binaryDigits_at]
  · have recvd := copy (3 + x.size) (by omega) (by omega)
    rw [show 3 + x.size + 256 = 259 + x.size by omega,inputMemory,code] at recvd
    rw [recvd]
    let pre : List ℤ := [2,0,(x.size:ℤ)] ++ (binaryDigits x).map Int.ofNat
    have len : pre.length = 3 + x.size := by simp [pre,lenX]; omega
    change (((pre ++ [0,(d.size:ℤ)]) ++ (binaryDigits d).map Int.ofNat).getD (3 + x.size) 0) = 0
    rw [getD_before _ _ _ _ (by simp [len]),getD_after _ _ _ _ (by rw [len]),
      len, Nat.sub_self]
    rfl

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

abbrev bootPointer := 43

def bankBootInstructions : Program :=
  [.arithmetic .add (.direct 258) (.constant 0) (.direct numeratorWidth),
   .arithmetic .add (.constant 259) (.constant 0) (.direct scanNumerator),
   .arithmetic .add (.direct numeratorWidth) (.constant 260) (.direct bootPointer),
   .arithmetic .add (.indirect bootPointer) (.constant 0) (.direct divisorWidth),
   .arithmetic .add (.direct bootPointer) (.constant 1) (.direct scanDivisor),
   .arithmetic .add (.constant 0) (.constant 0) (.indirect bootPointer),
   .arithmetic .add (.direct scanDivisor) (.direct divisorWidth) (.direct bootPointer),
   .arithmetic .add (.constant 0) (.constant 0) (.indirect bootPointer),
   .arithmetic .add (.direct bootPointer) (.constant 1) (.direct bootPointer),
   .arithmetic .add (.constant 0) (.constant 0) (.indirect bootPointer),
   .arithmetic .add (.direct scanDivisor) (.direct numeratorWidth) (.direct scanRemainder),
   .arithmetic .add (.direct scanRemainder) (.constant 2) (.direct scanRemainder)]

/-- Use the relocated inputs as the two initial active banks. Only the old
divisor width and the two vacant tail sentinels in high memory are written. -/
def bankBootBlock : Block := ⟨12, fun _ => bankBootInstructions.map Instr.deterministic⟩

set_option maxHeartbeats 1300000 in
-- Expose the disjoint addresses of the three initialized banks.
theorem bankBoot_checked_framed (P : Program) (pc x d : ℕ) (m : Memory)
    (loc : Occurs P pc bankBootBlock) (ready : RelocatedPair m x d) (order : d ≤ x) :
    let u := 259
    let L := x.size + 2
    let b := u + L
    let a := b + L
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 12,out⟩ 12 ∧
      TripleBanks a b u L ∧ RoundReady out a b u x d ∧
      (∀ B, BoundedMemory m B → 263+2*x.size≤B →
        BoundedPath P ⟨pc,m⟩ ⟨pc+12,out⟩ 12 B) ∧
      ((∀ j, 259≤j → j≠260+x.size → 0≤m j ∧ m j≤1) →
        (∀ j, 259≤j → 0≤out j ∧ out j≤1)) ∧
      (∀ j, 259+3*L≤j → out j=m j) := by
  let u := 259
  let L := x.size + 2
  let b := u + L
  let a := b + L
  let hdr := 260 + x.size
  let tail := b + d.size
  have atHeader : hdr + 1 = b := by dsimp [hdr,b,u,L]; omega
  have capD : d.size ≤ x.size := Nat.size_le_size order
  let s0 := Function.update m numeratorWidth (x.size:ℤ)
  let s1 := Function.update s0 scanNumerator (u:ℤ)
  let s2 := Function.update s1 bootPointer (hdr:ℤ)
  let s3 := Function.update s2 divisorWidth (d.size:ℤ)
  let s4 := Function.update s3 scanDivisor (b:ℤ)
  let s5 := Function.update s4 hdr 0
  let s6 := Function.update s5 bootPointer (tail:ℤ)
  let s7 := Function.update s6 tail 0
  let s8 := Function.update s7 bootPointer ((tail + 1:ℕ):ℤ)
  let s9 := Function.update s8 (tail + 1) 0
  let s10 := Function.update s9 scanRemainder ((b + x.size:ℕ):ℤ)
  let out := Function.update s10 scanRemainder (a:ℤ)
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct 258) (.constant 0) (.direct numeratorWidth) :=
    loc ⟨0, by change 0 < 12; decide⟩
  have f1 : P.getD (pc + 1) .halt =
      .arithmetic .add (.constant 259) (.constant 0) (.direct scanNumerator) :=
    loc ⟨1, by change 1 < 12; decide⟩
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct numeratorWidth) (.constant 260) (.direct bootPointer) :=
    loc ⟨2, by change 2 < 12; decide⟩
  have f3 : P.getD (pc + 3) .halt =
      .arithmetic .add (.indirect bootPointer) (.constant 0) (.direct divisorWidth) :=
    loc ⟨3, by change 3 < 12; decide⟩
  have f4 : P.getD (pc + 4) .halt =
      .arithmetic .add (.direct bootPointer) (.constant 1) (.direct scanDivisor) :=
    loc ⟨4, by change 4 < 12; decide⟩
  have f5 : P.getD (pc + 5) .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.indirect bootPointer) :=
    loc ⟨5, by change 5 < 12; decide⟩
  have f6 : P.getD (pc + 6) .halt =
      .arithmetic .add (.direct scanDivisor) (.direct divisorWidth) (.direct bootPointer) :=
    loc ⟨6, by change 6 < 12; decide⟩
  have f7 : P.getD (pc + 7) .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.indirect bootPointer) :=
    loc ⟨7, by change 7 < 12; decide⟩
  have f8 : P.getD (pc + 8) .halt =
      .arithmetic .add (.direct bootPointer) (.constant 1) (.direct bootPointer) :=
    loc ⟨8, by change 8 < 12; decide⟩
  have f9 : P.getD (pc + 9) .halt =
      .arithmetic .add (.constant 0) (.constant 0) (.indirect bootPointer) :=
    loc ⟨9, by change 9 < 12; decide⟩
  have f10 : P.getD (pc + 10) .halt =
      .arithmetic .add (.direct scanDivisor) (.direct numeratorWidth) (.direct scanRemainder) :=
    loc ⟨10, by change 10 < 12; decide⟩
  have f11 : P.getD (pc + 11) .halt =
      .arithmetic .add (.direct scanRemainder) (.constant 2) (.direct scanRemainder) :=
    loc ⟨11, by change 11 < 12; decide⟩
  dsimp only
  have passive (j : ℕ) (lo : 64 ≤ j) (h0 : j ≠ hdr) (h1 : j ≠ tail) (h2 : j ≠ tail + 1) : out j = m j := by
    simp only [out,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,s0,Function.update_of_ne h0,
      Function.update_of_ne h1,Function.update_of_ne h2,
      Function.update_of_ne (show j ≠ scanRemainder by change j ≠ 32;omega),
      Function.update_of_ne (show j ≠ scanDivisor by change j ≠ 33;omega),
      Function.update_of_ne (show j ≠ scanNumerator by change j ≠ 34;omega),
      Function.update_of_ne (show j ≠ numeratorWidth by change j ≠ 40;omega),
      Function.update_of_ne (show j ≠ divisorWidth by change j ≠ 41;omega),
      Function.update_of_ne (show j ≠ bootPointer by change j ≠ 43;omega)]
  have indirectAt (s : Memory) (j : ℕ) (h : s bootPointer = (j:ℤ)) :
      address s (.indirect bootPointer) = some j := by
    have n : (j:ℤ).toNat = j := by omega
    rw [address,h,if_pos (Int.natCast_nonneg _),n]
  have withPtr (s : Memory) (j : ℕ) (h : s bootPointer = (j:ℤ)) :
      ANTLocal.IntRAM.read s (.indirect bootPointer) = some (s j) := by
    have n : (j:ℤ).toNat = j := by omega
    rw [ANTLocal.IntRAM.read,h,if_pos (Int.natCast_nonneg _),n]
  have r0 : Path P ⟨pc,m⟩ ⟨pc + 1,s0⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s0,ready.numWidth]
  have r1 : Path P ⟨pc + 1,s0⟩ ⟨pc + 2,s1⟩ 1 := by
    apply path1
    rw [step,f1]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s1,u]
  have r2 : Path P ⟨pc + 2,s1⟩ ⟨pc + 3,s2⟩ 1 := by
    apply path1
    rw [step,f2]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s2,s1,s0,scanNumerator,numeratorWidth,hdr]
    ring
  have r3 : Path P ⟨pc + 3,s2⟩ ⟨pc + 4,s3⟩ 1 := by
    have fetch := withPtr s2 hdr (by simp [s2])
    have data : s2 hdr = (d.size:ℤ) := by
      have big : 260 ≤ hdr := by dsimp [hdr]; omega
      simp only [s2,s1,s0,Function.update_of_ne (show hdr ≠ 43 by omega),
        Function.update_of_ne (show hdr ≠ 34 by omega), Function.update_of_ne (show hdr ≠ 40 by omega)]
      exact ready.divWidth
    apply path1
    rw [step,f3]
    simp only [fetch,data]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s3]
  have r4 : Path P ⟨pc + 4,s3⟩ ⟨pc + 5,s4⟩ 1 := by
    apply path1
    rw [step,f4]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s4,s3,s2,divisorWidth,bootPointer,←atHeader]
  have r5 : Path P ⟨pc + 5,s4⟩ ⟨pc + 6,s5⟩ 1 := by
    have p : s4 bootPointer = (hdr:ℤ) := by simp [s4,s3,s2,scanDivisor,divisorWidth,bootPointer]
    apply path1
    rw [step,f5]
    simp [ANTLocal.IntRAM.read,arithmetic,indirectAt s4 hdr p,s5]
  have hdrHi : 260 ≤ hdr := by dsimp [hdr];omega
  have bh : 261 ≤ b := by omega
  have th : 261 ≤ tail := by dsimp [tail];omega
  have fiveA : s5 scanDivisor = (b:ℤ) := by
    simp [s5,s4,Function.update_of_ne (show scanDivisor ≠ hdr by change 33 ≠ hdr;omega)]
  have fiveB : s5 divisorWidth = (d.size:ℤ) := by
    simp [s5,s4,s3,Function.update_of_ne (show divisorWidth ≠ hdr by change 41 ≠ hdr;omega),
      scanDivisor,divisorWidth]
  have r6 : Path P ⟨pc + 6,s5⟩ ⟨pc + 7,s6⟩ 1 := by
    apply path1
    rw [step,f6]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s6,fiveA,fiveB,tail]
  have r7 : Path P ⟨pc + 7,s6⟩ ⟨pc + 8,s7⟩ 1 := by
    have p : s6 bootPointer = (tail:ℤ) := by simp [s6]
    apply path1
    rw [step,f7]
    simp [ANTLocal.IntRAM.read,arithmetic,indirectAt s6 tail p,s7]
  have r8 : Path P ⟨pc + 8,s7⟩ ⟨pc + 9,s8⟩ 1 := by
    have p : s7 bootPointer = (tail:ℤ) := by
      simp [s7,s6,Function.update_of_ne (show bootPointer ≠ tail by change 43 ≠ tail;omega)]
    apply path1
    rw [step,f8]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s8,p]
  have r9 : Path P ⟨pc + 9,s8⟩ ⟨pc + 10,s9⟩ 1 := by
    have p : s8 bootPointer = ((tail + 1:ℕ):ℤ) := by simp [s8]
    apply path1
    rw [step,f9]
    simp [ANTLocal.IntRAM.read,arithmetic,indirectAt s8 (tail + 1) p,s9]
  have regFrame (j : ℕ) (small : j < 64) (pr : j ≠ bootPointer) : s9 j = s4 j := by
    simp only [s9,s8,s7,s6,s5,Function.update_of_ne pr,
      Function.update_of_ne (show j ≠ hdr by omega),Function.update_of_ne (show j ≠ tail by omega),
      Function.update_of_ne (show j ≠ tail + 1 by omega)]
  have ahead : s9 scanDivisor = (b:ℤ) := (regFrame _ (by decide) (by decide)).trans (by simp [s4])
  have xhead : s9 numeratorWidth = (x.size:ℤ) := (regFrame _ (by decide) (by decide)).trans
    (by simp [s4,s3,s2,s1,s0,scanDivisor,divisorWidth,bootPointer,scanNumerator,numeratorWidth])
  have r10 : Path P ⟨pc + 10,s9⟩ ⟨pc + 11,s10⟩ 1 := by
    apply path1
    rw [step,f10]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s10,ahead,xhead]
  have r11 : Path P ⟨pc + 11,s10⟩ ⟨pc + 12,out⟩ 1 := by
    apply path1
    rw [step,f11]
    simp [ANTLocal.IntRAM.read,address,arithmetic,out,s10,a,L,add_assoc]
  have reach := path_trans (path_trans (path_trans (path_trans (path_trans r0 r1) r2) r3) r4) r5
  have final := path_trans (path_trans (path_trans (path_trans (path_trans reach r6) r7) r8) r9) r10
  have outReg (j : ℕ) (small : j < 64) (pr : j ≠ bootPointer) (other : j ≠ scanRemainder) : out j = s4 j :=
    (by simpa only [out,s10,Function.update_of_ne other] using regFrame j small pr)
  have highZero (j : ℕ) (lo : 64 ≤ j) : j = hdr ∨ j = tail ∨ j = tail + 1 → out j = 0 := by
    have regs : out j = s9 j := by
      simp only [out,s10,Function.update_of_ne (show j ≠ scanRemainder by change j ≠ 32;omega)]
    have neP : j ≠ bootPointer := by change j ≠ 43;omega
    rcases eq_or_ne j (tail + 1) with rfl|hne
    · intro _; simp [regs,s9]
    intro cases
    rw [regs]
    rcases cases with h|h|h
    · subst j
      simp only [s9,s8,s7,s6,s5,Function.update_of_ne neP,
        Function.update_of_ne hne,Function.update_of_ne (show hdr ≠ tail by omega),Function.update_self]
    · subst j
      simp only [s9,s8,s7,Function.update_of_ne neP,Function.update_of_ne hne,Function.update_self]
    · contradiction
  refine ⟨out,path_trans final r11,⟨by omega,(by omega),by decide,
    .inr (by omega),.inr (by omega),.inr (by omega)⟩,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · change out scanRemainder=(a:ℤ)
      simp [out]
    · change out scanDivisor=(b:ℤ)
      exact (outReg _ (by decide) (by decide) (by decide)).trans (by simp [s4])
    · change out scanNumerator=(u:ℤ)
      exact (outReg _ (by decide) (by decide) (by decide)).trans
        (by simp [s4,s3,s2,s1,scanDivisor,divisorWidth,bootPointer,scanNumerator])
    · simpa only [out,s10,Function.update_of_ne (by decide : numeratorWidth ≠ scanRemainder)] using xhead
    · exact (outReg _ (by decide) (by decide) (by decide)).trans
        (by simp [s4,s3,scanDivisor,divisorWidth])
    · intro i hi
      by_cases small : i < x.size
      · exact (passive _ (by omega) (by omega) (by dsimp [tail];omega) (by dsimp [tail];omega)).trans
          (ready.numerator i small)
      · rw [high_digit_zero (by omega : x.size ≤ i)]
        by_cases one : i = x.size
        · exact (passive _ (by omega) (by omega) (by dsimp [tail];omega) (by dsimp [tail];omega)).trans
            (by simpa [u,one] using ready.numSentinel)
        · have ep : u + i = hdr := by dsimp [u,hdr];omega
          exact highZero _ (by omega) (.inl ep)
    · intro i hi
      have index : b + i = 261 + x.size + i := by dsimp [b,u,L];omega
      by_cases small : i < d.size
      · exact (passive _ (by omega) (by omega) (by dsimp [tail];omega) (by dsimp [tail];omega)).trans
          (by rw [index]; exact ready.divisor i small)
      · rw [high_digit_zero (by omega : d.size ≤ i)]
        by_cases one : i = d.size
        · exact highZero _ (by omega) (.inr (.inl (by dsimp [tail];omega)))
        · exact highZero _ (by omega) (.inr (.inr (by dsimp [tail];omega)))
  · intro B safe room
    have cap0 : BoundedMemory s0 B := safe.write (by simp only [Int.natAbs_natCast]; omega)
    have cap1 : BoundedMemory s1 B := cap0.write (by dsimp [u]; norm_num; omega)
    have cap2 : BoundedMemory s2 B := cap1.write (by simp only [Int.natAbs_natCast]; dsimp [hdr]; omega)
    have cap3 : BoundedMemory s3 B := cap2.write (by simp only [Int.natAbs_natCast]; omega)
    have cap4 : BoundedMemory s4 B := cap3.write (by simp only [Int.natAbs_natCast]; dsimp [b,u,L]; omega)
    have cap5 : BoundedMemory s5 B := cap4.write (by simp)
    have cap6 : BoundedMemory s6 B := cap5.write (by simp only [Int.natAbs_natCast]; dsimp [tail,b,u,L]; omega)
    have cap7 : BoundedMemory s7 B := cap6.write (by simp)
    have cap8 : BoundedMemory s8 B := cap7.write (by simp only [Int.natAbs_natCast]; dsimp [tail,b,u,L]; omega)
    have cap9 : BoundedMemory s9 B := cap8.write (by simp)
    have cap10 : BoundedMemory s10 B := cap9.write (by simp only [Int.natAbs_natCast]; dsimp [b,u,L]; omega)
    have cap11 : BoundedMemory out B := cap10.write (by simp only [Int.natAbs_natCast]; dsimp [a,b,u,L]; omega)
    have a0 := BoundedPath.single r0 safe cap0
    have a1 := a0.trans (BoundedPath.single r1 cap0 cap1)
    have a2 := a1.trans (BoundedPath.single r2 cap1 cap2)
    have a3 := a2.trans (BoundedPath.single r3 cap2 cap3)
    have a4 := a3.trans (BoundedPath.single r4 cap3 cap4)
    have a5 := a4.trans (BoundedPath.single r5 cap4 cap5)
    have a6 := a5.trans (BoundedPath.single r6 cap5 cap6)
    have a7 := a6.trans (BoundedPath.single r7 cap6 cap7)
    have a8 := a7.trans (BoundedPath.single r8 cap7 cap8)
    have a9 := a8.trans (BoundedPath.single r9 cap8 cap9)
    have a10 := a9.trans (BoundedPath.single r10 cap9 cap10)
    exact a10.trans (BoundedPath.single r11 cap10 cap11)
  · intro hb j hj
    by_cases clear : j=hdr ∨ j=tail ∨ j=tail+1
    · rw [highZero _ (by omega) clear]
      norm_num
    · rw [passive _ (by omega) (by tauto) (by tauto) (by tauto)]
      exact hb j hj (by simpa [hdr] using (show j≠hdr by tauto))
  · intro j large
    exact passive j (by omega) (by dsimp [hdr,L] at *;omega)
      (by dsimp [tail,b,u,L] at *;omega) (by dsimp [tail,b,u,L] at *;omega)

theorem bankBoot_checked (P : Program) (pc x d : ℕ) (m : Memory)
    (loc : Occurs P pc bankBootBlock) (ready : RelocatedPair m x d) (order : d ≤ x) :
    let u := 259
    let L := x.size + 2
    let b := u + L
    let a := b + L
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 12,out⟩ 12 ∧
      TripleBanks a b u L ∧ RoundReady out a b u x d ∧
      (∀ B, BoundedMemory m B → 263+2*x.size≤B →
        BoundedPath P ⟨pc,m⟩ ⟨pc+12,out⟩ 12 B) ∧
      ((∀ j, 259≤j → j≠260+x.size → 0≤m j ∧ m j≤1) →
        (∀ j, 259≤j → 0≤out j ∧ out j≤1)) := by
  obtain ⟨out,reach,banks,live,safe,binary,_⟩ := bankBoot_checked_framed P pc x d m loc ready order
  exact ⟨out,reach,banks,live,safe,binary⟩


end ANT.Ch4.AdaptiveDivision
end


@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def outputCopyInstructions (pc : ℕ) : Program :=
  [.branch .eq (.direct 0) (.direct 2) (pc + 5),
   .arithmetic .add (.indirect 0) (.constant 0) (.indirect 1),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .branch .eq (.constant 0) (.constant 0) pc]

def outputCopyBlock : Block :=
  ⟨5, fun pc => (outputCopyInstructions pc).map Instr.deterministic⟩

/-- Copy to the output prefix, including the case where the destination
overlaps the already-read end of the source array. -/
theorem outputCopy_run (P : Program) (pc a n : ℕ) (data : ℕ → ℤ) (m : Memory)
    (loc : Occurs P pc outputCopyBlock) (above : 3 < a)
    (src : m 0 = (a : ℤ)) (dst : m 1 = 3) (endPtr : m 2 = ((a + n : ℕ) : ℤ))
    (word : ∀ j < n, m (a + j) = data j) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 5,out⟩ (1 + 5 * n) ∧ out 1 = ((3 + n:ℕ):ℤ) ∧
      ∀ j < n, out (3 + j) = data j := by
  have f0 : P.getD pc .halt = .branch .eq (.direct 0) (.direct 2) (pc + 5) :=
    loc ⟨0,by change 0 < 5;decide⟩
  have f1 : P.getD (pc + 1) .halt = .arithmetic .add (.indirect 0) (.constant 0) (.indirect 1) :=
    loc ⟨1,by change 1 < 5;decide⟩
  have f2 : P.getD (pc + 2) .halt = .arithmetic .add (.direct 0) (.constant 1) (.direct 0) :=
    loc ⟨2,by change 2 < 5;decide⟩
  have f3 : P.getD (pc + 3) .halt = .arithmetic .add (.direct 1) (.constant 1) (.direct 1) :=
    loc ⟨3,by change 3 < 5;decide⟩
  have f4 : P.getD (pc + 4) .halt = .branch .eq (.constant 0) (.constant 0) pc :=
    loc ⟨4,by change 4 < 5;decide⟩
  have go (remaining j : ℕ) (left : j + remaining = n) (s : Memory)
      (inPtr : s 0 = ((a + j:ℕ):ℤ)) (outPtr : s 1 = ((3 + j:ℕ):ℤ))
      (close : s 2 = ((a + n:ℕ):ℤ)) (done : ∀ k < j, s (3 + k) = data k)
      (live : ∀ k < n, j ≤ k → s (a + k) = data k) :
      ∃ out, Path P ⟨pc,s⟩ ⟨pc + 5,out⟩ (1 + 5 * remaining) ∧
        out 1 = ((3 + n:ℕ):ℤ) ∧ ∀ k < n, out (3 + k) = data k := by
    induction remaining generalizing s j with
    | zero =>
      have same : j = n := by omega
      have stop : Path P ⟨pc,s⟩ ⟨pc + 5,s⟩ 1 := by
        apply path1
        rw [step,f0]
        simp [ANTLocal.IntRAM.read,comparison,inPtr,close,same]
      exact ⟨s,by simpa using stop,by simpa only [same] using outPtr,
        fun k hk => done k (by omega)⟩
    | succ r ih =>
      let t := Function.update s (3 + j) (data j)
      let v := Function.update t 0 ((a + j + 1:ℕ):ℤ)
      let q := Function.update v 1 ((3 + j + 1:ℕ):ℤ)
      have fresh : j < n := by omega
      have go : Path P ⟨pc,s⟩ ⟨pc + 1,s⟩ 1 := by
        apply path1
        rw [step,f0]
        simp [ANTLocal.IntRAM.read,comparison,inPtr,close]
        omega
      have copy : Path P ⟨pc + 1,s⟩ ⟨pc + 2,t⟩ 1 := by
        have hv : ((a + j:ℕ):ℤ).toNat = a + j := by omega
        have hd : ((3 + j:ℕ):ℤ).toNat = 3 + j := by omega
        have payload : ANTLocal.IntRAM.read s (.indirect 0) = some (data j) := by
          rw [ANTLocal.IntRAM.read,inPtr,if_pos (Int.natCast_nonneg _),hv,live _ fresh le_rfl]
        have target : address s (.indirect 1) = some (3 + j) := by
          rw [address,outPtr,if_pos (Int.natCast_nonneg _),hd]
        apply path1
        rw [step,f1]
        simp only [payload,target]
        simp [ANTLocal.IntRAM.read,arithmetic,t]
      have stepA : Path P ⟨pc + 2,t⟩ ⟨pc + 3,v⟩ 1 := by
        have t0 : t 0 = ((a + j:ℕ):ℤ) :=
          (Function.update_of_ne (by omega : 0 ≠ 3 + j) _ _).trans inPtr
        apply path1
        rw [step,f2]
        simp [ANTLocal.IntRAM.read,address,arithmetic,t0,v]
      have stepB : Path P ⟨pc + 3,v⟩ ⟨pc + 4,q⟩ 1 := by
        have v1 : v 1 = ((3 + j:ℕ):ℤ) :=
          (Function.update_of_ne (by decide : (1:ℕ) ≠ 0) _ _).trans
            ((Function.update_of_ne (by omega : 1 ≠ 3 + j) _ _).trans outPtr)
        apply path1
        rw [step,f3]
        simp [ANTLocal.IntRAM.read,address,arithmetic,v1,q]
      have again : Path P ⟨pc + 4,q⟩ ⟨pc,q⟩ 1 := by
        apply path1
        rw [step,f4]
        simp [ANTLocal.IntRAM.read,comparison]
      have kept (k : ℕ) (above : 3 ≤ k) (ne : k ≠ 3 + j) : q k = s k := by
        simp only [q,v,t,Function.update_of_ne (show k ≠ 0 by omega),
          Function.update_of_ne (show k ≠ 1 by omega),Function.update_of_ne ne]
      have end' : q 2 = ((a + n:ℕ):ℤ) := by
        simpa only [q,v,t,Function.update_of_ne (by decide : (2:ℕ) ≠ 0),
          Function.update_of_ne (by decide : (2:ℕ) ≠ 1),Function.update_of_ne (by omega : 2 ≠ 3 + j)]
          using close
      have newDone (k : ℕ) (hk : k < j + 1) : q (3 + k) = data k := by
        by_cases eq : k = j
        · simp [eq,q,v,t,Function.update_of_ne (show 3 + j ≠ 0 by omega),
            Function.update_of_ne (show 3 + j ≠ 1 by omega)]
        · exact (kept _ (by omega) (by omega)).trans (done k (by omega))
      have newLive (k : ℕ) (hk : k < n) (le : j + 1 ≤ k) : q (a + k) = data k :=
        (kept _ (by omega) (by omega)).trans (live k hk (by omega))
      obtain ⟨out,finish,end',digits⟩ := ih (j + 1) (by omega) q
        (by simp [q,v,add_assoc]) (by simp [q,add_assoc]) end' newDone newLive
      have head := path_trans (path_trans (path_trans (path_trans go copy) stepA) stepB) again
      exact ⟨out,bound_mono (path_trans head finish) (by omega),end',digits⟩
  exact go n 0 (by omega) m (by simpa using src) (by simpa using dst) endPtr
    (by omega) (fun k hk _ => word k hk)

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def outputSetupInstructions (pc : ℕ) : Program :=
  [.arithmetic .add (.direct scanNumerator) (.constant 0) (.direct 0),
   .arithmetic .add (.constant 3) (.constant 0) (.direct 1),
   .arithmetic .add (.direct numeratorWidth) (.constant 0) (.direct 2),
   .branch .ne (.direct 2) (.constant 0) (pc + 5),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
   .arithmetic .add (.direct 0) (.direct 2) (.direct 2)]

def outputHeaderInstructions : Program :=
  [.arithmetic .sub (.direct 1) (.constant 3) (.direct 2),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 1),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 0)]

def outputSetupBlock : Block :=
  ⟨6,fun pc => (outputSetupInstructions pc).map Instr.deterministic⟩

def outputHeaderBlock : Block :=
  ⟨3,fun _ => outputHeaderInstructions.map Instr.deterministic⟩

def canonicalGcdOutput : Block :=
  seq outputSetupBlock (seq outputCopyBlock outputHeaderBlock)

private theorem gcdOutput_parts {P : Program} {pc : ℕ}
    (loc : Occurs P pc canonicalGcdOutput) :
    Occurs P pc outputSetupBlock ∧ Occurs P (pc + 6) outputCopyBlock ∧
      Occurs P (pc + 11) outputHeaderBlock := by
  change Occurs P pc (seq outputSetupBlock (seq outputCopyBlock outputHeaderBlock)) at loc
  have tail := seqRight loc rfl
  have header : Occurs P (pc + 6 + 5) outputHeaderBlock := seqRight tail rfl
  rw [show pc + 6 + 5 = pc + 11 by omega] at header
  exact ⟨seqLeft loc rfl,seqLeft tail rfl,header⟩

set_option maxHeartbeats 1100000 in
-- Serialize the final bank with a separately checked overlapping copy.
theorem canonicalGcdOutput_checked (P : Program) (pc a x : ℕ) (m : Memory)
    (loc : Occurs P pc canonicalGcdOutput) (aBig : 64 ≤ a)
    (ptr : m scanNumerator = (a : ℤ)) (width : m numeratorWidth = (x.size:ℤ))
    (digits : PaddedBits m a x) (B : ℕ) (safe : BoundedMemory m B)
    (room : a+bitLength (x:ℤ)≤B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 14,out⟩ (10 + 5 * bitLength x) B ∧
      outputMatches out [(x:ℤ)] := by
  obtain ⟨setup,body,header⟩ := gcdOutput_parts loc
  let n := (binaryDigits x).length
  have nEq : n = max 1 x.size := binaryDigits_width x
  let s := Function.update m 0 (a:ℤ)
  let t := Function.update s 1 3
  let u := Function.update t 2 (x.size:ℤ)
  let v := Function.update t 2 (n:ℤ)
  let q := Function.update v 2 ((a + n:ℕ):ℤ)
  have f0 : P.getD pc .halt =
      .arithmetic .add (.direct scanNumerator) (.constant 0) (.direct 0) :=
    setup ⟨0,by change 0 < 6;decide⟩
  have f1 : P.getD (pc + 1) .halt = .arithmetic .add (.constant 3) (.constant 0) (.direct 1) :=
    setup ⟨1,by change 1 < 6;decide⟩
  have f2 : P.getD (pc + 2) .halt =
      .arithmetic .add (.direct numeratorWidth) (.constant 0) (.direct 2) :=
    setup ⟨2,by change 2 < 6;decide⟩
  have f3 : P.getD (pc + 3) .halt = .branch .ne (.direct 2) (.constant 0) (pc + 5) :=
    setup ⟨3,by change 3 < 6;decide⟩
  have f4 : P.getD (pc + 4) .halt = .arithmetic .add (.constant 1) (.constant 0) (.direct 2) :=
    setup ⟨4,by change 4 < 6;decide⟩
  have f5 : P.getD (pc + 5) .halt = .arithmetic .add (.direct 0) (.direct 2) (.direct 2) :=
    setup ⟨5,by change 5 < 6;decide⟩
  have f11 : P.getD (pc + 11) .halt = .arithmetic .sub (.direct 1) (.constant 3) (.direct 2) :=
    header ⟨0,by change 0 < 3;decide⟩
  have f12 : P.getD (pc + 12) .halt = .arithmetic .add (.constant 0) (.constant 0) (.direct 1) :=
    header ⟨1,by change 1 < 3;decide⟩
  have f13 : P.getD (pc + 13) .halt = .arithmetic .add (.constant 1) (.constant 0) (.direct 0) :=
    header ⟨2,by change 2 < 3;decide⟩
  have r0 : Path P ⟨pc,m⟩ ⟨pc + 1,s⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,s,ptr]
  have r1 : Path P ⟨pc + 1,s⟩ ⟨pc + 2,t⟩ 1 := by
    apply path1
    rw [step,f1]
    simp [ANTLocal.IntRAM.read,address,arithmetic,t]
  have r2 : Path P ⟨pc + 2,t⟩ ⟨pc + 3,u⟩ 1 := by
    apply path1
    rw [step,f2]
    simp [ANTLocal.IntRAM.read,address,arithmetic,u,t,s,numeratorWidth,width]
  have len : n=bitLength (x:ℤ) := by simp [bitLength,nEq]
  have dim : x.size≤n := by rw [nEq]; exact Nat.le_max_right _ _
  rw [← len] at room
  have capS : BoundedMemory s B := safe.write (by simp only [Int.natAbs_natCast]; omega)
  have capT : BoundedMemory t B := capS.write (by norm_num; omega)
  have capU : BoundedMemory u B := capT.write (by simp only [Int.natAbs_natCast]; omega)
  have capV : BoundedMemory v B := capT.write (by simp only [Int.natAbs_natCast]; omega)
  have capQ : BoundedMemory q B := capV.write (by simpa only [Int.natAbs_natCast] using room)
  have branch : BoundedPath P ⟨pc + 3,u⟩ ⟨pc + 5,v⟩ 2 B := by
    by_cases zero : x.size = 0
    · have unit : n = 1 := by rw [nEq,zero]; rfl
      have first : Path P ⟨pc + 3,u⟩ ⟨pc + 4,u⟩ 1 := by
        apply path1
        rw [step,f3]
        simp [ANTLocal.IntRAM.read,comparison,u,zero]
      have next : Path P ⟨pc + 4,u⟩ ⟨pc + 5,v⟩ 1 := by
        apply path1
        rw [step,f4]
        simp [ANTLocal.IntRAM.read,address,arithmetic,u,v,unit]
      exact (BoundedPath.single first capU capU).trans (BoundedPath.single next capU capV)
    · have stable : n = x.size := nEq.trans (max_eq_right (Nat.pos_of_ne_zero zero))
      have first : Path P ⟨pc + 3,u⟩ ⟨pc + 5,v⟩ 1 := by
        apply path1
        rw [step,f3]
        simp [ANTLocal.IntRAM.read,comparison,u,v,stable,zero]
      exact (BoundedPath.single first capU capV).widen (by decide)
  have r5 : Path P ⟨pc + 5,v⟩ ⟨pc + 6,q⟩ 1 := by
    apply path1
    rw [step,f5]
    simp [ANTLocal.IntRAM.read,address,arithmetic,q,v,t,s]
  have inBits (i : ℕ) (hi : i < n) : q (a + i) = ((binaryDigits x).getD i 0:ℤ) := by
    rw [binaryDigits_at]
    have before : q (a + i) = m (a + i) := by
      simp only [q,v,t,s,Function.update_of_ne (show a + i ≠ 0 by omega),
        Function.update_of_ne (show a + i ≠ 1 by omega),Function.update_of_ne (show a + i ≠ 2 by omega)]
    exact before.trans (digits i (by omega))
  have fetchCopy (j : ℕ) (hj : j<5) :
      P.getD ((pc+6)+j) .halt=(outputCopyInstructions (pc+6)).getD j .halt := by
    have same := body ⟨j,show j<outputCopyBlock.length from hj⟩
    simp only [outputCopyBlock,deterministicCode,List.getD_eq_getElem?_getD,
      List.getElem?_map, Option.map_map, Function.comp_def] at same ⊢
    rw [same]
    cases (outputCopyInstructions (pc+6))[j]? <;> rfl
  obtain ⟨copied,copyTime,outputEnd,result,_⟩ :=
    traceCopy_run P (pc + 6) a 3 n (fun i => ((binaryDigits x).getD i 0:ℤ)) q fetchCopy
      (by omega) le_rfl (Or.inl (by omega)) (by simp [q,v,t,s]) (by simp [q,v,t])
      (by simp [q]) inBits B capQ room (by omega)
  let mid := Function.update copied 2 (n:ℤ)
  let last := Function.update mid 1 0
  let out := Function.update last 0 1
  have r11 : Path P ⟨pc + 11,copied⟩ ⟨pc + 12,mid⟩ 1 := by
    apply path1
    rw [step,f11]
    simp [ANTLocal.IntRAM.read,address,arithmetic,mid,outputEnd]
  have r12 : Path P ⟨pc + 12,mid⟩ ⟨pc + 13,last⟩ 1 := by
    apply path1
    rw [step,f12]
    simp [ANTLocal.IntRAM.read,address,arithmetic,last]
  have r13 : Path P ⟨pc + 13,last⟩ ⟨pc + 14,out⟩ 1 := by
    apply path1
    rw [step,f13]
    simp [ANTLocal.IntRAM.read,address,arithmetic,out]
  have head0 := (BoundedPath.single r0 safe capS).trans (BoundedPath.single r1 capS capT)
  have head1 := (head0.trans (BoundedPath.single r2 capT capU)).trans branch
  have head2 := head1.trans (BoundedPath.single r5 capV capQ)
  have capMid : BoundedMemory mid B := copyTime.output.write (by simp only [Int.natAbs_natCast]; omega)
  have capLast : BoundedMemory last B := capMid.write (by simp)
  have capOut : BoundedMemory out B := capLast.write (by norm_num; omega)
  have tail1 := (head2.trans copyTime).trans (BoundedPath.single r11 copyTime.output capMid)
  have final := (tail1.trans (BoundedPath.single r12 capMid capLast)).trans
    (BoundedPath.single r13 capLast capOut)
  refine ⟨out,final.widen ?_,?_⟩
  · rw [← len]
    omega
  · have code : serialize [(x:ℤ)] = [1,0,(n:ℤ)] ++ (binaryDigits x).map Int.ofNat := by
      simp [serialize,serializeInteger,n]
    intro i hi
    rw [code] at hi ⊢
    by_cases h : i < 3
    · interval_cases i <;> simp [out,last,mid]
    · have jEq : 3 + (i-3) = i := by omega
      have total : ([1,0,(n:ℤ)] ++ (binaryDigits x).map Int.ofNat : List ℤ).length = 3 + n := by
        simp [n]
        omega
      rw [total] at hi
      have digit := result (i-3) (by omega)
      rw [jEq] at digit
      rw [getD_after _ _ _ _ (by simpa using h),show ([1,0,(n:ℤ)] : List ℤ).length = 3 by rfl]
      simp only [out,last,mid,Function.update_of_ne (show i ≠ 0 by omega),
        Function.update_of_ne (show i ≠ 1 by omega),Function.update_of_ne (show i ≠ 2 by omega)]
      rw [digit]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_eq_getElem (show i-3 < (binaryDigits x).length by omega),
        Option.map_some,Option.getD_some]
      rfl

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def positiveEuclidBody : Block :=
  seq bankBootBlock (seq adaptiveLoopBlock canonicalGcdOutput)

def positiveEuclidProgram : Program :=
  ScalarEuclid.relocationCode ++ deterministicCode (positiveEuclidBody.emit 9) ++ [.halt]

set_option maxHeartbeats 1250000 in
-- Reduce the length of the concrete embedded tape.
private theorem positiveBodyPlaced : Occurs positiveEuclidProgram 9 positiveEuclidBody := by
  intro i
  have enough : i.val < 108 := i.isLt
  change (ScalarEuclid.relocationCode ++ deterministicCode (positiveEuclidBody.emit 9) ++
    [Instruction.halt]).getD (9 + i.val) .halt =
    (deterministicCode (positiveEuclidBody.emit 9)).getD i.val .halt
  rw [List.append_assoc,getD_after _ _ _ _ (by change 9 ≤ 9 + i.val;omega),
    show ScalarEuclid.relocationCode.length = 9 by rfl,Nat.add_sub_cancel_left,
    getD_before _ _ _ _ (by change i.val < 108;exact enough)]


end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision
open ANTLocal ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode Instr)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def serializedEnvelope (x d : ℕ) : ℕ :=
  1048576*((serialize (EuclidInput x d)).length+1)^2

def relocationTicks (x d : ℕ) : ℕ :=
  4+(5*((serialize (EuclidInput x d)).length-2)+1)

theorem input_width_accounting (x d : ℕ) :
    (serialize (EuclidInput x d)).length=bitLength x+bitLength d+5 := by
  rw [euclidInput_len,binaryDigits_width,binaryDigits_width]
  rfl

theorem bitLength_nat_pos (x : ℕ) (pos : 0<x) : bitLength (x:ℤ)=x.size := by
  rw [bitLength,Int.natAbs_natCast,max_eq_right (Nat.size_pos.mpr pos)]

set_option maxHeartbeats 1600000 in
theorem positiveBoot_bounded_framed (P : Program) (x d : ℕ) (positive : 0<d) (order : d≤x)
    (reloc : ∀ i<9,P.getD i .halt=(deterministicCode ((setup false).emit 0)).getD i .halt)
    (boot : Occurs P 9 bankBootBlock) :
    let I := EuclidInput x d
    let L := x.size+2
    let u := 259
    let b := u+L
    let a := b+L
    ∃ out, BoundedPath P ⟨0,inputMemory I⟩ ⟨21,out⟩
        (relocationTicks x d+12) (serializedEnvelope x d) ∧
      TripleBanks a b u L ∧ RoundReady out a b u x d ∧
      (∀ j, 259≤j → 0≤out j ∧ out j≤1) ∧
      (∀ j, 259+3*L≤j → out j=0) := by
  let I := EuclidInput x d
  let n := (serialize I).length
  let B := serializedEnvelope x d
  have hpos := positive.trans_le order
  have nn : n=x.size+d.size+5 := by
    rw [show n=(serialize (EuclidInput x d)).length from rfl,input_width_accounting,
      bitLength_nat_pos x hpos,bitLength_nat_pos d positive]
  have bootRoom : 263+2*x.size≤B := by
    change _ ≤1048576*(n+1)^2
    have h : 1≤n+1 := by omega
    have sq : n+1≤(n+1)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ h
    have xCap : x.size≤n := by omega
    nlinarith only [sq,xCap]
  have growth : 4096*(n+1)≤B := by
    change _ ≤1048576*(n+1)^2
    have h : 1≤n+1 := by omega
    have sq : n+1≤(n+1)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ h
    nlinarith only [sq]
  obtain ⟨s,runS,_,copy,limit⟩ := ScalarEuclid.relocation_prefix P reloc I x d rfl
  have rel' (i : ℕ) (hi : i<TwoSquaresMachine.InputRelocation.displacement false+5) :
      P.getD (0+i) .halt=(deterministicCode ((setup false).emit 0)).getD i .halt := by
    simpa only [Nat.zero_add] using reloc i (by simpa [TwoSquaresMachine.InputRelocation.displacement] using hi)
  obtain ⟨m,runM,frame⟩ := TwoSquaresMachine.SetupWords.relocated_frame P 0 false (x:ℤ) (d:ℤ) rel'
  have mm : run P ⟨0,inputMemory I⟩ (relocationTicks x d) = some ⟨9,m⟩ := runM
  have eq : m=s := congrArg State.memory (Option.some.inj (mm.symm.trans runS))
  have prepared := relocatedPair_inputs x d positive order s copy
  have high : ∀ j, 259≤j → j≠260+x.size → 0≤s j ∧ s j≤1 := by
    intro j hj hex
    have small : ∀ q k : ℕ, 0≤(((q/2^k)%2:ℕ):ℤ) ∧ (((q/2^k)%2:ℕ):ℤ)≤1 := by
      intro q k
      have bit := Nat.mod_lt (q/2^k) (by decide : 0<2)
      exact ⟨Int.natCast_nonneg _,by exact_mod_cast (show (q/2^k)%2≤1 from by omega)⟩
    by_cases left : j<259+x.size
    · have idx : 259+(j-259)=j := by omega
      have data := prepared.numerator (j-259) (by omega)
      rw [idx] at data
      rw [data]
      exact small _ _
    · by_cases sign : j=259+x.size
      · rw [sign,prepared.numSentinel]; norm_num
      · by_cases next : j<261+x.size+d.size
        · have low : 261+x.size ≤ j := by omega
          have idx : 261+x.size+(j-(261+x.size))=j := by omega
          have data := prepared.divisor (j-(261+x.size)) (by omega)
          rw [idx] at data
          rw [data]
          exact small _ _
        · have tail := frame j (by omega) (Or.inr (by change n+256≤j; omega))
          rw [eq] at tail
          change s j=(serialize I).getD j 0 at tail
          have nil : (serialize I)[j]?=none := List.getElem?_eq_none (by change n≤j; omega)
          rw [tail,List.getD_eq_getElem?_getD,nil]
          decide
  have start : BoundedPath P ⟨0,inputMemory I⟩ ⟨9,s⟩ (relocationTicks x d) B :=
    ⟨_,le_rfl,runS,fun elapsed he state rs j => (limit elapsed he state rs j).trans growth⟩
  obtain ⟨out,_,banks,ready,bootSafe,bootHigh,bootFrame⟩ := bankBoot_checked_framed P 9 x d s boot prepared order
  refine ⟨out,start.trans (bootSafe B start.output bootRoom),banks,ready,bootHigh high,?_⟩
  intro j hj
  rw [bootFrame j hj]
  have dWidth : d.size ≤ x.size := Nat.size_le_size order
  change 259+3*(x.size+2) ≤ j at hj
  have tail := frame j (by omega) (Or.inr (by change n+256≤j;omega))
  rw [eq] at tail
  change s j=(serialize I).getD j 0 at tail
  have nil : (serialize I)[j]?=none := List.getElem?_eq_none (by change n≤j;omega)
  rw [tail,List.getD_eq_getElem?_getD,nil] <;> rfl

theorem positiveBoot_bounded (P : Program) (x d : ℕ) (positive : 0<d) (order : d≤x)
    (reloc : ∀ i<9,P.getD i .halt=(deterministicCode ((setup false).emit 0)).getD i .halt)
    (boot : Occurs P 9 bankBootBlock) :
    let I := EuclidInput x d
    let L := x.size+2
    let u := 259
    let b := u+L
    let a := b+L
    ∃ out, BoundedPath P ⟨0,inputMemory I⟩ ⟨21,out⟩
        (relocationTicks x d+12) (serializedEnvelope x d) ∧
      TripleBanks a b u L ∧ RoundReady out a b u x d ∧
      ∀ j, 259≤j → 0≤out j ∧ out j≤1 := by
  obtain ⟨out,reach,banks,live,binary,_⟩ := positiveBoot_bounded_framed P x d positive order reloc boot
  exact ⟨out,reach,banks,live,binary⟩


end ANT.Ch4.AdaptiveDivision
end



@[expose] public section
namespace ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.IntRAM

structure Aff where
  base : ℤ
  scale : ℤ
  deriving DecidableEq, Inhabited

def Aff.at (a : Aff) (L : ℕ) : ℤ := a.base + a.scale * L
def add (a b : Aff) : Aff := ⟨a.base + b.base,a.scale + b.scale⟩
def neg (a : Aff) : Aff := ⟨-a.base,-a.scale⟩
def affineLe (a b : Aff) : Bool := decide (a.base ≤ b.base ∧ a.scale ≤ b.scale)
theorem affineLe_sound {a b : Aff} (h : affineLe a b = true) (L : ℕ) : a.at L ≤ b.at L := by
  simp [affineLe] at h
  simp only [Aff.at]
  gcongr
  · exact h.1
  · exact h.2

structure Box where
  low : Aff
  high : Aff
  deriving DecidableEq, Inhabited

def Inside (L : ℕ) (x : ℤ) (b : Box) : Prop := b.low.at L ≤ x ∧ x ≤ b.high.at L
def literal (x y : ℤ) : Box := ⟨⟨x,0⟩,⟨y,0⟩⟩
def bits : Box := literal 0 1
def enclosing (outer inner : Box) : Bool :=
  affineLe outer.low inner.low && affineLe inner.high outer.high
theorem enclosing_sound {L x} {l s : Box} (holds : Inside L x s) (h : enclosing l s = true) :
    Inside L x l := by
  simp only [enclosing,Bool.and_eq_true] at h
  exact ⟨(affineLe_sound h.1 L).trans holds.1,holds.2.trans (affineLe_sound h.2 L)⟩

def plus (a b : Box) : Box := ⟨add a.low b.low,add a.high b.high⟩
def minus (a b : Box) : Box := ⟨add a.low (neg b.high),add a.high (neg b.low)⟩

def physicalAddress : Box := ⟨⟨259,0⟩,⟨264,5⟩⟩
def physicalValue : Box := ⟨⟨-264,-5⟩,⟨264,5⟩⟩

abbrev Slots := ℕ → Option Box
structure Tag where
  slot : Slots
  ordered : Bool := false

def boundedSlot (g : Tag) (i : ℕ) : Option Box :=
  if i < 64 then g.slot i else none

def BinaryHeap (stop : ℕ) (m : Memory) : Prop :=
  ∀ i, 259 ≤ i → i < stop → 0 ≤ m i ∧ m i ≤ 1

def StoreBound (B : ℕ) (m : Memory) : Prop := ∀ i, (m i).natAbs ≤ B

structure Good (L stop B : ℕ) (g : Tag) (m : Memory) : Prop where
  slots : ∀ i, ∀ b, boundedSlot g i = some b → Inside L (m i) b
  ordered : g.ordered = true → m 41 ≤ m 40
  heap : BinaryHeap stop m
  bound : StoreBound B m

def getBox (g : Tag) : Operand → Option Box
  | .constant v => some (literal v v)
  | .direct i => boundedSlot g i
  | .indirect i => do
    let addr ← boundedSlot g i
    if enclosing physicalAddress addr then some bits else none

theorem address_in_heap {L stop : ℕ} {p : ℤ}
    (high : 264 + 5*L < stop) (h : Inside L p physicalAddress) :
    0 ≤ p ∧ 259 ≤ p.toNat ∧ p.toNat < stop := by
  simp [Inside,physicalAddress,Aff.at] at h
  omega

theorem read_sound {L stop B g m a x box} (s : Good L stop B g m)
    (separate : 264+5*L < stop) (b : getBox g a = some box) (r : ANTLocal.IntRAM.read m a = some x) :
    Inside L x box := by
  cases a with
  | constant v =>
    simp only [getBox,Option.some.injEq] at b
    simp only [ANTLocal.IntRAM.read,Option.some.injEq] at r
    subst box; subst x
    simp [Inside,literal,Aff.at]
  | direct i =>
    simp only [ANTLocal.IntRAM.read,Option.some.injEq] at r
    subst x
    exact s.slots i box b
  | indirect i =>
    cases found : boundedSlot g i with
    | none => simp [getBox,found] at b
    | some addr =>
      by_cases well : enclosing physicalAddress addr = true
      · simp [getBox,found,well] at b
        subst box
        have physical := enclosing_sound (s.slots i addr found) well
        obtain ⟨sign,lo,hi⟩ := address_in_heap separate physical
        simp [ANTLocal.IntRAM.read,sign] at r
        subst x
        simpa [Inside,bits,literal,Aff.at] using s.heap (m i).toNat lo hi
      · simp [getBox,found,well] at b

def mathBox (g : Tag) (o : Arithmetic) (x y : Operand) : Option Box := do
  let a ← getBox g x
  let b ← getBox g y
  match o with
  | .add => return plus a b
  | .sub =>
      if x == .direct 40 && y == .direct 41 && g.ordered then
        return ⟨⟨0,0⟩,(minus a b).high⟩
      else return minus a b
  | _ => none

theorem math_sound {L stop B g m a b x y z box op} (s : Good L stop B g m)
    (separate : 264+5*L < stop) (certificate : mathBox g op a b = some box)
    (left : ANTLocal.IntRAM.read m a = some x) (right : ANTLocal.IntRAM.read m b = some y)
    (answer : arithmetic op x y = some z) : Inside L z box := by
  cases aa : getBox g a with
  | none => simp [mathBox,aa] at certificate
  | some aaBox =>
    cases bb : getBox g b with
    | none => simp [mathBox,aa,bb] at certificate
    | some bbBox =>
      obtain ⟨loX,hiX⟩ := read_sound s separate aa left
      obtain ⟨loY,hiY⟩ := read_sound s separate bb right
      cases op <;> simp [mathBox,aa,bb] at certificate
      · simp [arithmetic] at answer
        subst z
        subst box
        simp only [Inside,plus,add,Aff.at] at *
        constructor <;> linarith
      · simp [arithmetic] at answer
        subst z
        split at certificate
        next special =>
          obtain ⟨⟨ha,hb⟩,ord⟩ := special
          subst a; subst b
          simp only [Option.some.injEq] at certificate
          simp only [ANTLocal.IntRAM.read,Option.some.injEq] at left right
          subst x;subst y;subst box
          have less := s.ordered ord
          simp only [Inside,minus,add,neg,Aff.at] at *
          constructor <;> linarith
        next _ =>
          simp only [Option.some.injEq] at certificate
          subst box
          simp only [Inside,minus,add,neg,Aff.at] at *
          constructor <;> linarith

def minAff (a b : Aff) : Aff := if affineLe a b then a else b
def maxAff (a b : Aff) : Aff := if affineLe a b then b else a
def refineTop (h : Aff) (b : Box) : Box := ⟨b.low,minAff b.high h⟩
def refineBottom (l : Aff) (b : Box) : Box := ⟨maxAff b.low l,b.high⟩

theorem refineTop_sound {L x b hi} (h : Inside L x b) (small : x ≤ Aff.at hi L) :
    Inside L x (refineTop hi b) := by
  refine ⟨h.1,?_⟩
  simp only [refineTop,minAff]
  split <;> first | exact h.2 | exact small

theorem refineBottom_sound {L x b lo} (h : Inside L x b) (large : Aff.at lo L ≤ x) :
    Inside L x (refineBottom lo b) := by
  refine ⟨?_,h.2⟩
  simp only [refineBottom,maxAff]
  split <;> first | exact h.1 | exact large

def branchRef (g : Tag) (op : Comparison) (a b : Operand) (taken : Bool) : Slots :=
  fun i => do
    let prior ← boundedSlot g i
    if a == .direct i then
      match op,b,taken with
      | .eq,.constant 0,true => some (literal 0 0)
      | .eq,.constant 0,false =>
          if affineLe ⟨0,0⟩ prior.low then some (refineBottom ⟨1,0⟩ prior) else some prior
      | .ge,.constant 0,true => some (refineBottom ⟨0,0⟩ prior)
      | .ge,.constant 0,false => some (refineTop ⟨-1,0⟩ prior)
      | .ge,.direct j,false =>
          match boundedSlot g j with
          | none => some prior
          | some rhs => some (refineTop (add rhs.high ⟨-1,0⟩) prior)
      | _,_,_ => some prior
    else some prior

theorem branchRef_sound {L stop B g m a b x y} (s : Good L stop B g m)
    (op : Comparison) (left : ANTLocal.IntRAM.read m a = some x) (right : ANTLocal.IntRAM.read m b = some y) :
    ∀ i box, branchRef g op a b (comparison op x y) i = some box → Inside L (m i) box := by
  intro i box h
  cases available : boundedSlot g i with
  | none => simp [branchRef, available] at h
  | some prior =>
    have known := s.slots i prior available
    by_cases direct : a = .direct i
    · subst a
      simp only [ANTLocal.IntRAM.read,Option.some.injEq] at left
      subst x
      cases op <;> cases b <;> simp [branchRef,available] at h
      all_goals try (subst box;exact known)
      · rename_i k
        simp only [ANTLocal.IntRAM.read,Option.some.injEq] at right
        subst y
        by_cases kz : k=0
        · subst k
          by_cases h0 : m i=0
          · simp [comparison,h0] at h
            subst box
            simp [Inside,literal,Aff.at,h0]
          · simp [comparison,h0] at h
            split at h
            · rename_i nonneg
              simp only [Option.some.injEq] at h
              subst box
              have z := affineLe_sound (by simpa using nonneg) L
              apply refineBottom_sound known
              have lower := known.1
              simp [Aff.at] at z lower ⊢
              omega
            · simp only [Option.some.injEq] at h
              subst box;exact known
        · cases kb : comparison .eq (m i) k <;> simp [kb,kz] at h <;> subst box <;> exact known
      · rename_i k
        simp only [ANTLocal.IntRAM.read,Option.some.injEq] at right
        subst y
        by_cases kz : k=0
        · subst k
          by_cases h0 : 0≤m i
          · simp [comparison,h0] at h
            subst box
            exact refineBottom_sound known (by simpa [Aff.at] using h0)
          · simp [comparison,h0] at h
            subst box
            apply refineTop_sound known
            simp [Aff.at]
            omega
        · cases kb : comparison .ge (m i) k <;> simp [kb,kz] at h <;> subst box <;> exact known
      · rename_i j
        simp only [ANTLocal.IntRAM.read,Option.some.injEq] at right
        subst y
        by_cases h0 : m j ≤ m i
        · simp [comparison,h0] at h
          subst box
          exact known
        · simp [comparison,h0] at h
          cases rb : boundedSlot g j with
          | none => simp [rb] at h;subst box;exact known
          | some rhs =>
            simp [rb] at h
            subst box
            apply refineTop_sound known
            have upper := (s.slots j rhs rb).2
            simp only [add,Aff.at,zero_add] at *
            linarith
    · simp [branchRef,available,direct] at h
      subst box
      exact known


def checkSlots (source target : Slots) : Bool :=
  (List.range 64).all fun i =>
    match target i with
    | none => true
    | some goal =>
      match source i with
      | none => false
      | some guess => enclosing goal guess

theorem checkSlot_sound {source : Slots} {g : Tag} {L i box} {m : Memory}
    (ok : checkSlots source (boundedSlot g) = true)
    (facts : ∀ i box, source i = some box → Inside L (m i) box)
    (required : boundedSlot g i = some box) : Inside L (m i) box := by
  have localIndex : i < 64 := by
    by_contra h
    simp [boundedSlot,h] at required
  have check := List.all_eq_true.mp ok i (List.mem_range.mpr localIndex)
  cases known : source i with
  | none => simp [required,known] at check
  | some found =>
    have sub : enclosing box found = true := by simpa [required,known] using check
    exact enclosing_sound (facts i found known) sub

def checkOrder (g g' : Tag) (w : Option ℕ) : Bool :=
  !g'.ordered || (g.ordered && w != some 40 && w != some 41)

def checkWrite (g g' : Tag) (d : Destination) (v : Box) : Bool :=
  enclosing physicalValue v &&
    match d with
    | .direct i =>
      decide (i < 64) && checkOrder g g' (some i) &&
        checkSlots (Function.update (boundedSlot g) i (some v)) (boundedSlot g')
    | .indirect i =>
      match boundedSlot g i with
      | none => false
      | some ptr =>
        enclosing physicalAddress ptr && enclosing bits v && checkOrder g g' none &&
          checkSlots (boundedSlot g) (boundedSlot g')

theorem boundedUpdate {B : ℕ} {m : Memory} {i : ℕ} {x : ℤ}
    (h : StoreBound B m) (xBound : x.natAbs ≤ B) :
    StoreBound B (Function.update m i x) := by
  intro k
  by_cases same : k = i
  · subst k
    simpa only [Function.update_self] using xBound
  · simpa only [Function.update_of_ne same] using h k

theorem write_sound {L stop B g g' m dest bx z k} (s : Good L stop B g m)
    (separate : 264+5*L < stop) (budget : 264+5*L ≤ B)
    (cert : checkWrite g g' dest bx = true) (ad : address m dest = some k)
    (val : Inside L z bx) : Good L stop B g' (Function.update m k z) := by
  simp only [checkWrite,Bool.and_eq_true] at cert
  have zp := enclosing_sound val cert.1
  have zBound : z.natAbs ≤ B := by
    simp [Inside,physicalValue,Aff.at] at zp
    omega
  cases dest with
  | direct i =>
    simp only [address,Option.some.injEq] at ad
    subst k
    have parts := cert.2
    simp only [Bool.and_eq_true] at parts
    obtain ⟨⟨checkLocal,order⟩,slots⟩ := parts
    have low : i < 64 := of_decide_eq_true checkLocal
    refine ⟨fun j box req => checkSlot_sound slots ?_ req,?_,?_,boundedUpdate s.bound zBound⟩
    · intro j b read
      by_cases same : j = i
      · subst j
        simp only [Function.update_self,Option.some.injEq] at read
        subst b
        simpa only [Function.update_self] using val
      · simp only [Function.update_of_ne same] at read ⊢
        exact s.slots j b read
    · intro required
      simp [checkOrder,required] at order
      obtain ⟨⟨earlier,neq40⟩,neq41⟩ := order
      have neq40' : 40 ≠ i := by omega
      have neq41' : 41 ≠ i := by omega
      simpa only [Function.update_of_ne neq40',Function.update_of_ne neq41'] using
        s.ordered earlier
    · intro j lower upper
      rw [Function.update_of_ne (by omega : j ≠ i)]
      exact s.heap j lower upper
  | indirect i =>
    cases ptr : boundedSlot g i with
    | none => simp [ptr] at cert
    | some ptrBox =>
      simp only [ptr,Bool.and_eq_true] at cert
      obtain ⟨⟨⟨safe,binary⟩,order⟩,slots⟩ := cert.2
      have where' := enclosing_sound (s.slots i ptrBox ptr) safe
      obtain ⟨nonneg,low,high⟩ := address_in_heap separate where'
      simp [address,nonneg] at ad
      subst k
      have pass (j : ℕ) (b : Box) (ok : boundedSlot g j = some b) :
          Inside L (Function.update m (m i).toNat z j) b := by
        have below : j < 64 := by
          by_contra no
          simp [boundedSlot,no] at ok
        rw [Function.update_of_ne (by omega : j ≠ (m i).toNat)]
        exact s.slots j b ok
      refine ⟨fun _ _ => checkSlot_sound slots pass,?_,?_,boundedUpdate s.bound zBound⟩
      · intro required
        simp [checkOrder,required] at order
        simpa only [Function.update_of_ne (by omega : 41 ≠ (m i).toNat),
          Function.update_of_ne (by omega : 40 ≠ (m i).toNat)] using s.ordered order
      · intro j lower upper
        by_cases same : j = (m i).toNat
        · subst j
          rw [Function.update_self]
          simpa [Inside,bits,literal,Aff.at] using enclosing_sound val binary
        · rw [Function.update_of_ne same]
          exact s.heap j lower upper

def constantBranch (op : Comparison) (a b : Operand) : Option Bool :=
  match a,b with
  | .constant x,.constant y => some (comparison op x y)
  | _,_ => none

def checkBranch (g g' : Tag) (op : Comparison) (a b : Operand) (taken : Bool) : Bool :=
  checkOrder g g' none && checkSlots (branchRef g op a b taken) (boundedSlot g')

def accepted (tags : ℕ → Tag) (pc : ℕ) : Instruction → Bool
  | .halt => true
  | .arithmetic op a b dest =>
    match mathBox (tags pc) op a b with
    | some v => checkWrite (tags pc) (tags (pc+1)) dest v
    | none => false
  | .branch op a b dst =>
    let yes := checkBranch (tags pc) (tags dst) op a b true
    let no := checkBranch (tags pc) (tags (pc+1)) op a b false
    match constantBranch op a b with
    | none => yes && no
    | some true => yes
    | some false => no

theorem branch_sound {L stop B g g' m a b x y} (s : Good L stop B g m)
    (op : Comparison) (l : ANTLocal.IntRAM.read m a = some x)
    (r : ANTLocal.IntRAM.read m b = some y)
    (cert : checkBranch g g' op a b (comparison op x y) = true) :
    Good L stop B g' m := by
  simp only [checkBranch,Bool.and_eq_true] at cert
  refine ⟨fun _ _ => checkSlot_sound cert.2 (branchRef_sound s op l r),?_,s.heap,s.bound⟩
  intro relevant
  have ord := cert.1
  simp [checkOrder,relevant] at ord
  exact s.ordered ord

theorem constantBranch_sound {m a b x y} (op : Comparison)
    (l : ANTLocal.IntRAM.read m a = some x) (r : ANTLocal.IntRAM.read m b = some y) :
    constantBranch op a b = none ∨ constantBranch op a b = some (comparison op x y) := by
  cases a <;> cases b <;> simp [constantBranch]
  simp only [ANTLocal.IntRAM.read,Option.some.injEq] at l r
  subst x;subst y;rfl

theorem step_safe {P tags s t L stop B}
    (sep : 264+5*L < stop) (budget : 264+5*L ≤ B)
    (good : Good L stop B (tags s.pc) s.memory)
    (cert : accepted tags s.pc (P.getD s.pc .halt) = true)
    (execute : step P s = some t) : Good L stop B (tags t.pc) t.memory := by
  unfold step at execute
  cases code : P.getD s.pc .halt with
  | halt => rw [code] at execute; contradiction
  | arithmetic op a b dest =>
    rw [code] at cert execute
    cases mv : mathBox (tags s.pc) op a b with
    | none => simp [accepted,mv] at cert
    | some bx =>
      have checked : checkWrite (tags s.pc) (tags (s.pc+1)) dest bx = true := by
        simpa [accepted,mv] using cert
      cases l : ANTLocal.IntRAM.read s.memory a with
      | none => simp [l] at execute
      | some x =>
        cases r : ANTLocal.IntRAM.read s.memory b with
        | none => simp [l,r] at execute
        | some y =>
          cases c : arithmetic op x y with
          | none => simp [l,r,c] at execute
          | some z =>
            cases d : address s.memory dest with
            | none => simp [l,r,c,d] at execute
            | some k =>
              simp [l,r,c,d] at execute
              subst t
              exact write_sound good sep budget checked d (math_sound good sep mv l r c)
  | branch op a b dst =>
    rw [code] at cert execute
    cases l : ANTLocal.IntRAM.read s.memory a with
    | none => simp [l] at execute
    | some x =>
      cases r : ANTLocal.IntRAM.read s.memory b with
      | none => simp [l,r] at execute
      | some y =>
        have choice := constantBranch_sound op l r
        have allowed (out : Bool) (branch : comparison op x y = out) :
            checkBranch (tags s.pc) (tags (if out then dst else s.pc+1))
              op a b out = true := by
          rw [branch] at choice
          rcases choice with empty|fixed
          · have both := cert
            simp only [accepted,empty,Bool.and_eq_true] at both
            cases out
            · exact both.2
            · exact both.1
          · cases out <;> simpa [accepted,fixed] using cert
        simp [l,r] at execute
        subst t
        exact branch_sound good op l r (allowed _ rfl)

end ANT.Ch4.AdaptiveDivision.StoreSafety
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision.StoreSafety
/- The row index is the instruction offset within the Euclidean round.
The interval verifier below checks every transition against the assembled program. -/
def roundSlots (pc i : ℕ) : Option Box :=
  match i with
  | 5 =>
    if (5 ≤ pc ∧ pc ≤ 79) then some ⟨⟨1,0⟩,⟨1,1⟩⟩
    else none
  | 13 =>
    if pc = 6 ∨ (13 ≤ pc ∧ pc ≤ 20) ∨ (28 ≤ pc ∧ pc ≤ 31) ∨ (40 ≤ pc ∧ pc ≤ 44) ∨ (59 ≤ pc ∧ pc ≤ 79) then some ⟨⟨0,0⟩,⟨1,1⟩⟩
    else if (7 ≤ pc ∧ pc ≤ 11) ∨ (21 ≤ pc ∧ pc ≤ 26) ∨ (32 ≤ pc ∧ pc ≤ 38) ∨ (45 ≤ pc ∧ pc ≤ 57) then some ⟨⟨0,0⟩,⟨0,1⟩⟩
    else if pc = 12 ∨ pc = 27 ∨ pc = 39 ∨ pc = 58 then some ⟨⟨1,0⟩,⟨1,1⟩⟩
    else none
  | 14 =>
    if pc = 30 then some ⟨⟨0,0⟩,⟨0,0⟩⟩
    else if (31 ≤ pc ∧ pc ≤ 62) then some ⟨⟨(-1),0⟩,⟨1,0⟩⟩
    else none
  | 15 =>
    if (9 ≤ pc ∧ pc ≤ 12) ∨ (23 ≤ pc ∧ pc ≤ 27) ∨ (34 ≤ pc ∧ pc ≤ 39) ∨ (47 ≤ pc ∧ pc ≤ 58) then some ⟨⟨0,0⟩,⟨1,0⟩⟩
    else none
  | 16 =>
    if (36 ≤ pc ∧ pc ≤ 39) ∨ (49 ≤ pc ∧ pc ≤ 58) then some ⟨⟨0,0⟩,⟨1,0⟩⟩
    else none
  | 17 =>
    if pc = 50 then some ⟨⟨(-1),0⟩,⟨1,0⟩⟩
    else if (51 ≤ pc ∧ pc ≤ 52) then some ⟨⟨(-2),0⟩,⟨1,0⟩⟩
    else if pc = 53 then some ⟨⟨(-2),0⟩,⟨(-1),0⟩⟩
    else if (54 ≤ pc ∧ pc ≤ 58) then some ⟨⟨0,0⟩,⟨1,0⟩⟩
    else none
  | 18 =>
    if pc = 19 ∨ pc = 43 ∨ (52 ≤ pc ∧ pc ≤ 54) then some ⟨⟨0,0⟩,⟨0,0⟩⟩
    else if (20 ≤ pc ∧ pc ≤ 42) ∨ (44 ≤ pc ∧ pc ≤ 51) ∨ (55 ≤ pc ∧ pc ≤ 62) then some ⟨⟨0,0⟩,⟨1,0⟩⟩
    else none
  | 19 =>
    if (8 ≤ pc ∧ pc ≤ 9) then some ⟨⟨260,0⟩,⟨260,4⟩⟩
    else if (10 ≤ pc ∧ pc ≤ 12) ∨ (16 ≤ pc ∧ pc ≤ 62) ∨ (67 ≤ pc ∧ pc ≤ 69) then some ⟨⟨259,0⟩,⟨259,3⟩⟩
    else if pc = 66 then some ⟨⟨260,0⟩,⟨260,3⟩⟩
    else if (71 ≤ pc ∧ pc ≤ 72) then some ⟨⟨259,0⟩,⟨260,3⟩⟩
    else if (73 ≤ pc ∧ pc ≤ 79) then some ⟨⟨260,0⟩,⟨261,3⟩⟩
    else none
  | 23 =>
    if pc = 60 then some ⟨⟨1,0⟩,⟨1,0⟩⟩
    else if pc = 62 then some ⟨⟨0,0⟩,⟨1,0⟩⟩
    else none
  | 32 =>
    if (0 ≤ pc ∧ pc ≤ 79) then some ⟨⟨259,0⟩,⟨259,2⟩⟩
    else none
  | 33 =>
    if (0 ≤ pc ∧ pc ≤ 79) then some ⟨⟨259,0⟩,⟨259,2⟩⟩
    else none
  | 34 =>
    if (0 ≤ pc ∧ pc ≤ 79) then some ⟨⟨259,0⟩,⟨259,2⟩⟩
    else none
  | 35 =>
    if (1 ≤ pc ∧ pc ≤ 79) then some ⟨⟨1,0⟩,⟨1,1⟩⟩
    else none
  | 36 =>
    if (17 ≤ pc ∧ pc ≤ 62) then some ⟨⟨0,0⟩,⟨1,0⟩⟩
    else none
  | 37 =>
    if pc = 2 ∨ (15 ≤ pc ∧ pc ≤ 62) then some ⟨⟨0,0⟩,⟨0,1⟩⟩
    else if (3 ≤ pc ∧ pc ≤ 12) ∨ pc = 14 then some ⟨⟨1,0⟩,⟨1,1⟩⟩
    else if pc = 13 then some ⟨⟨0,0⟩,⟨1,1⟩⟩
    else if (63 ≤ pc ∧ pc ≤ 79) then some ⟨⟨0,0⟩,⟨0,0⟩⟩
    else none
  | 38 =>
    if (4 ≤ pc ∧ pc ≤ 79) then some ⟨⟨260,0⟩,⟨260,3⟩⟩
    else none
  | 39 =>
    if pc = 64 ∨ (70 ≤ pc ∧ pc ≤ 79) then some ⟨⟨0,0⟩,⟨1,1⟩⟩
    else if (65 ≤ pc ∧ pc ≤ 68) then some ⟨⟨1,0⟩,⟨1,1⟩⟩
    else if pc = 69 then some ⟨⟨0,0⟩,⟨0,1⟩⟩
    else none
  | 40 =>
    if (0 ≤ pc ∧ pc ≤ 79) then some ⟨⟨0,0⟩,⟨0,1⟩⟩
    else none
  | 41 =>
    if (0 ≤ pc ∧ pc ≤ 79) then some ⟨⟨0,0⟩,⟨0,1⟩⟩
    else none
  | 42 =>
    if (75 ≤ pc ∧ pc ≤ 79) then some ⟨⟨259,0⟩,⟨259,2⟩⟩
    else none
  | _ => none

def roundTag (pc : ℕ) : Tag := ⟨roundSlots pc,decide (pc < 2)⟩

open ANT.Ch4.AdaptiveDivision
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)

def roundTape : Program := deterministicCode (adaptiveRoundBlock.emit 0)

private def checkWindow (start len : ℕ) : Bool :=
  (List.range len).all fun i =>
    let pc := start+i
    accepted roundTag pc (roundTape.getD pc .halt)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 24000 in
private theorem window0 : checkWindow 0 10 = true := by decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 24000 in
private theorem window10 : checkWindow 10 10 = true := by decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 24000 in
private theorem window20 : checkWindow 20 10 = true := by decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 24000 in
private theorem window30 : checkWindow 30 10 = true := by decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 24000 in
private theorem window40 : checkWindow 40 10 = true := by decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 24000 in
private theorem window50 : checkWindow 50 10 = true := by decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 24000 in
private theorem window60 : checkWindow 60 10 = true := by decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 24000 in
private theorem window70 : checkWindow 70 10 = true := by decide


def BoundedPath (P : Program) (s t : State) (ticks B : ℕ) : Prop :=
  ∃ fuel ≤ ticks, run P s fuel = some t ∧
    ∀ elapsed ≤ fuel, ∀ v, run P s elapsed = some v → StoreBound B v.memory

private theorem roundAccepted (i : ℕ) (hi : i < 80) :
    accepted roundTag i (roundTape.getD i .halt) = true := by
  have lift {k : ℕ} (low : k ≤ i) (high : i < k + 10) (ok : checkWindow k 10 = true) :
      accepted roundTag i (roundTape.getD i .halt) = true := by
    have q := List.all_eq_true.mp ok (i-k) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le low] using q
  by_cases h10 : i < 10
  · exact lift (by omega) h10 window0
  by_cases h20 : i < 20
  · exact lift (by omega) h20 window10
  by_cases h30 : i < 30
  · exact lift (by omega) h30 window20
  by_cases h40 : i < 40
  · exact lift (by omega) h40 window30
  by_cases h50 : i < 50
  · exact lift (by omega) h50 window40
  by_cases h60 : i < 60
  · exact lift (by omega) h60 window50
  by_cases h70 : i < 70
  · exact lift (by omega) h70 window60
  · exact lift (by omega) hi window70

private theorem tapeLength : roundTape.length = 80 := rfl

private theorem acceptsWhole (pc : ℕ) :
    accepted roundTag pc (roundTape.getD pc .halt) = true := by
  by_cases h : pc < 80
  · exact roundAccepted pc h
  · rw [List.getD_eq_default _ _ (by rw [tapeLength]; omega)]
    rfl

private theorem isolatedRound_store (L stop B : ℕ) (m : Memory)
    (separated : 264 + 5 * L < stop) (room : 264 + 5 * L ≤ B)
    (init : Good L stop B (roundTag 0) m) (elapsed : ℕ) (out : State)
    (execution : run roundTape ⟨0,m⟩ elapsed = some out) :
    Good L stop B (roundTag out.pc) out.memory := by
  induction elapsed generalizing out with
  | zero =>
    change some ⟨0,m⟩ = some out at execution
    have same := Option.some.inj execution
    subst out
    exact init
  | succ k ih =>
    rw [run] at execution
    cases early : run roundTape ⟨0,m⟩ k with
    | none => simp [early] at execution
    | some mid =>
      rw [early,Option.bind_some] at execution
      exact step_safe separated room (ih mid early) (acceptsWhole mid.pc) execution

def shiftInstruction (base : ℕ) : Instruction → Instruction
  | .branch op a b target => .branch op a b (base + target)
  | ins => ins

def shiftState (base : ℕ) (s : State) : State := ⟨base + s.pc,s.memory⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
-- Normalize the fixed offsets in the complete tape once.
private theorem shiftedRoundTape (base : ℕ) :
    deterministicCode (adaptiveRoundBlock.emit base) =
      roundTape.map (shiftInstruction base) := rfl

private theorem shiftedRoundInstruction (base : ℕ) (i : Fin 80) :
    (deterministicCode (adaptiveRoundBlock.emit base)).getD i.val .halt =
      shiftInstruction base (roundTape.getD i.val .halt) := by
  rw [shiftedRoundTape]
  have mapped := List.getD_map (l := roundTape) (n := i.val)
    (d := Instruction.halt) (shiftInstruction base)
  simpa only [show shiftInstruction base .halt = .halt by rfl] using mapped

private theorem roundTapePlaced : Occurs roundTape 0 adaptiveRoundBlock := by
  intro i
  simp only [Nat.zero_add,roundTape]

private theorem shiftStep {P : Program} {base : ℕ} (placed : Occurs P base adaptiveRoundBlock)
    {s t : State} (execution : step roundTape s = some t) :
    step P (shiftState base s) = some (shiftState base t) := by
  have live : s.pc < 80 := by
    by_contra h
    have halts : roundTape.getD s.pc .halt = .halt :=
      List.getD_eq_default _ _ (by rw [tapeLength]; omega)
    rw [step,halts] at execution
    contradiction
  have code : P.getD (base + s.pc) .halt =
      shiftInstruction base (roundTape.getD s.pc .halt) :=
    (placed ⟨s.pc,live⟩).trans (shiftedRoundInstruction base ⟨s.pc,live⟩)
  rw [step] at execution ⊢
  change (match P.getD (base + s.pc) .halt with
    | .halt => none
    | .arithmetic op a b dest => do
        let x ← ANTLocal.IntRAM.read s.memory a
        let y ← ANTLocal.IntRAM.read s.memory b
        let z ← arithmetic op x y
        let addr ← address s.memory dest
        return ⟨base + s.pc + 1,Function.update s.memory addr z⟩
    | .branch op a b target => do
        let x ← ANTLocal.IntRAM.read s.memory a
        let y ← ANTLocal.IntRAM.read s.memory b
        return ⟨if comparison op x y then target else base + s.pc + 1,s.memory⟩) =
      some (shiftState base t)
  rw [code]
  cases op : roundTape.getD s.pc .halt with
  | halt => rw [op] at execution; contradiction
  | arithmetic o a b dest =>
    rw [op] at execution
    cases l : ANTLocal.IntRAM.read s.memory a with
    | none => simp [l] at execution
    | some x =>
      cases r : ANTLocal.IntRAM.read s.memory b with
      | none => simp [l,r] at execution
      | some y =>
        cases v : arithmetic o x y with
        | none => simp [l,r,v] at execution
        | some z =>
          cases d : address s.memory dest with
          | none => simp [l,r,v,d] at execution
          | some k =>
            simp [l,r,v,d] at execution
            subst t
            simp [shiftInstruction,l,r,v,d,shiftState,Nat.add_assoc]
  | branch o a b target =>
    rw [op] at execution
    cases l : ANTLocal.IntRAM.read s.memory a with
    | none => simp [l] at execution
    | some x =>
      cases r : ANTLocal.IntRAM.read s.memory b with
      | none => simp [l,r] at execution
      | some y =>
        cases taken : comparison o x y <;> simp [l,r,taken] at execution <;> subst t
        all_goals simp [shiftInstruction,l,r,taken,shiftState,Nat.add_assoc]

private theorem shiftRun {P : Program} {base : ℕ} (placed : Occurs P base adaptiveRoundBlock)
    (m : Memory) (elapsed : ℕ) (out : State) (r : run roundTape ⟨0,m⟩ elapsed = some out) :
    run P ⟨base,m⟩ elapsed = some (shiftState base out) := by
  induction elapsed generalizing out with
  | zero =>
    have same := Option.some.inj r
    subst out
    simp [run,shiftState]
  | succ k ih =>
    rw [run] at r ⊢
    cases mid : run roundTape ⟨0,m⟩ k with
    | none => simp [mid] at r
    | some s =>
      rw [ih _ mid,Option.bind_some]
      rw [mid,Option.bind_some] at r
      exact shiftStep placed r

private theorem splitRun {P : Program} {s : State} (a b : ℕ) :
    run P s (a + b) = (run P s a).bind (fun u => run P u b) := by
  induction b with
  | zero => cases run P s a <;> rfl
  | succ k ih => rw [Nat.add_succ,run,ih]; simp [Option.bind_assoc,run]

/-- Bounded replay of the same relocatable arithmetic round, from canonical
bank powers to the next two canonical integer words. The binary window
stops before the trace array, whose metadata cells can contain arbitrary
values within the uniform scalar bound. -/
theorem adaptiveRound_store (P : Program) (pc a b u L x d stop B : ℕ) (m : Memory)
    (placed : Occurs P pc adaptiveRoundBlock)
    (banks : TripleBanks a b u L) (ready : RoundReady m a b u x d)
    (positive : 0 < d) (order : d ≤ x) (capacity : x.size + 2 ≤ L)
    (aLo : 259 ≤ a) (bLo : 259 ≤ b) (uLo : 259 ≤ u)
    (aHi : a ≤ 259 + 2 * L) (bHi : b ≤ 259 + 2 * L) (uHi : u ≤ 259 + 2 * L)
    (separated : 264 + 5 * L < stop) (room : 264 + 5 * L ≤ B)
    (binary : BinaryHeap stop m) (bound : StoreBound B m) :
    let t := x.size-d.size + 1
    let w := d.size + 1
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc + 80,out⟩ (20 + 13 * w + t * (20 + 32 * w)) B ∧
      RoundReady out u a b d (x%d) ∧ TripleBanks u a b L ∧ BinaryHeap stop out ∧
      (∀ k, 64 ≤ k → (k < a ∨ a + L ≤ k) → out k = m k) := by
  have boot : Good L stop B (roundTag 0) m := by
    refine ⟨?_,?_,binary,bound⟩
    · intro i box present
      by_cases small : i < 64
      · interval_cases i <;> simp [roundTag,roundSlots,boundedSlot] at present
        all_goals subst box
        all_goals simp only [Inside,Aff.at,zero_mul,add_zero,zero_add]
        · rw [ready.remPtr];omega
        · rw [ready.divPtr];omega
        · rw [ready.numPtr];omega
        · rw [ready.numWidth];omega
        · have le := Nat.size_le_size order
          rw [ready.divWidth];omega
      · simp [boundedSlot,small] at present
    · intro _
      rw [← show numeratorWidth = 40 by rfl,← show divisorWidth = 41 by rfl,
        ready.divWidth,ready.numWidth]
      exact_mod_cast Nat.size_le_size order
  obtain ⟨out,ran,answer,geometry,frame⟩ :=
    adaptiveRound_run roundTape 0 a b u L x d m (adaptiveRound_placement roundTapePlaced)
      banks ready positive order capacity
  obtain ⟨fuel,time,execution⟩ := ran
  have finalSafety := isolatedRound_store L stop B m separated room boot fuel _ execution
  refine ⟨out,⟨fuel,time,?_,?_⟩,answer,geometry,finalSafety.heap,frame⟩
  · exact shiftRun placed m fuel _ execution
  · intro elapsed le state r
    have join : fuel = elapsed + (fuel-elapsed) := by omega
    rw [join,splitRun] at execution
    cases earlierRun : run roundTape ⟨0,m⟩ elapsed with
    | none => simp [earlierRun] at execution
    | some earlier =>
      have actual := shiftRun placed m elapsed earlier earlierRun
      have eq := Option.some.inj (r.symm.trans actual)
      rw [eq]
      exact (isolatedRound_store L stop B m separated room boot elapsed earlier earlierRun).bound

end ANT.Ch4.AdaptiveDivision.StoreSafety
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision.StoreSafety

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

private theorem getD_before {α : Type} (l r : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

set_option maxHeartbeats 1250000 in
-- Resolve the composed tape length once before opening the branch.
private theorem loopBodyPlaced {P : Program} {pc : ℕ} (h : Occurs P pc adaptiveLoopBlock) :
    Occurs P (pc + 1) adaptiveRoundBlock := by
  intro i
  have e := h ⟨1 + i.val,by change 1 + i.val < 82; have : i.val < 80 := i.isLt;omega⟩
  change P.getD (pc + (1 + i.val)) .halt =
    (deterministicCode (adaptiveLoopBlock.emit pc)).getD (1 + i.val) .halt at e
  rw [show deterministicCode (adaptiveLoopBlock.emit pc) =
      .branch .eq (.direct divisorWidth) (.constant 0) (pc + 82) ::
        (deterministicCode (adaptiveRoundBlock.emit (pc + 1)) ++
          [.branch .eq (.constant 0) (.constant 0) pc]) by
       simp [adaptiveLoopBlock, loopUntil, deterministicCode, List.map_append, jump,
         adaptiveRoundBlock, seq, widthSetupBlock, adaptiveRemainderBlock, trimBlock,
         padRemainderBlock, rotateBanksBlock]] at e
  rw [Nat.add_comm 1 i.val] at e
  change P.getD (pc + (i.val + 1)) .halt =
    (deterministicCode (adaptiveRoundBlock.emit (pc + 1)) ++
        [Instruction.branch .eq (.constant 0) (.constant 0) pc]).getD i.val .halt at e
  have tapeLen : (deterministicCode (adaptiveRoundBlock.emit (pc+1))).length = 80 := rfl
  have inTape : i.val < (deterministicCode (adaptiveRoundBlock.emit (pc+1))).length := by
    rw [tapeLen]
    exact i.isLt
  rw [getD_before _ _ _ _ inTape] at e
  rw [show pc + (i.val + 1) = pc + 1 + i.val by omega] at e
  exact e

theorem boundedPath_trans {P s t u B a b}
    (first : BoundedPath P s t a B) (last : BoundedPath P t u b B) :
    BoundedPath P s u (a+b) B := by
  obtain ⟨x,hx,ra,ca⟩ := first
  obtain ⟨y,hy,rb,cb⟩ := last
  refine ⟨x+y,Nat.add_le_add hx hy,by rw [splitRun,ra,Option.bind_some]; exact rb,?_⟩
  intro e et v reachable
  by_cases short : e ≤ x
  · exact ca _ short _ reachable
  · have split : e=x+(e-x) := by omega
    rw [split,splitRun,ra,Option.bind_some] at reachable
    exact cb _ (by omega) _ reachable

theorem boundedPath_mono {P s t B a b}
    (path : BoundedPath P s t a B) (longer : a ≤ b) : BoundedPath P s t b B := by
  obtain ⟨fuel,clock,execute,cap⟩ := path
  exact ⟨fuel,clock.trans longer,execute,cap⟩

theorem unchangedStep {P pc q m B} (r : step P ⟨pc,m⟩ = some ⟨q,m⟩)
    (safe : StoreBound B m) : BoundedPath P ⟨pc,m⟩ ⟨q,m⟩ 1 B := by
  refine ⟨1,le_rfl,r,?_⟩
  intro elapsed range s execute
  have e : elapsed=0 ∨ elapsed=1 := by omega
  rcases e with rfl|rfl
  · have same := Option.some.inj execute
    subst s
    exact safe
  · change step P ⟨pc,m⟩ = some s at execute
    have same := Option.some.inj (execute.symm.trans r)
    subst s
    exact safe

structure BankWindow (a b u L : ℕ) : Prop where
  aLo : 259 ≤ a
  bLo : 259 ≤ b
  uLo : 259 ≤ u
  aHi : a ≤ 259+2*L
  bHi : b ≤ 259+2*L
  uHi : u ≤ 259+2*L

set_option maxHeartbeats 2300000 in
/-- Repeat the arithmetic rounds under one uniform memory bound. All actual
prefixes of the run satisfy this bound, including the last failed loop test. -/
theorem adaptiveLoop_store (P : Program) (pc a b u L x d stop B : ℕ) (m : Memory)
    (placed : Occurs P pc adaptiveLoopBlock)
    (banks : TripleBanks a b u L) (ready : RoundReady m a b u x d)
    (order : d ≤ x) (capacity : x.size+2 ≤ L)
    (aLo : 259 ≤ a) (bLo : 259 ≤ b) (uLo : 259 ≤ u)
    (aHi : a ≤ 259+2*L) (bHi : b ≤ 259+2*L) (uHi : u ≤ 259+2*L)
    (separate : 264+5*L < stop) (room : 264+5*L ≤ B)
    (binary : BinaryHeap stop m) (bound : StoreBound B m) :
    ∃ out a' b' u', BoundedPath P ⟨pc,m⟩ ⟨pc+82,out⟩ (euclidMachineClock x d) B ∧
      RoundReady out a' b' u' (Nat.gcd x d) 0 ∧ TripleBanks a' b' u' L ∧ BinaryHeap stop out ∧ BankWindow a' b' u' L := by
  have test : P.getD pc .halt = .branch .eq (.direct divisorWidth) (.constant 0) (pc+82) :=
    placed ⟨0,by change 0<82;decide⟩
  have returnJump : P.getD (pc+81) .halt = .branch .eq (.constant 0) (.constant 0) pc :=
    placed ⟨81,by change 81<82;decide⟩
  induction d using Nat.strong_induction_on generalizing a b u x m with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      have halt : step P ⟨pc,m⟩ = some ⟨pc+82,m⟩ := by
        rw [step,test]
        simp [ANTLocal.IntRAM.read,comparison,ready.divWidth,Nat.size_zero]
      rw [euclidMachineClock,dif_pos rfl,Nat.gcd_zero_right]
      exact ⟨m,a,b,u,unchangedStep halt bound,ready,banks,binary,⟨aLo,bLo,uLo,aHi,bHi,uHi⟩⟩
    · have positive := Nat.pos_of_ne_zero zero
      have smaller := Nat.mod_lt x positive
      have guard : step P ⟨pc,m⟩ = some ⟨pc+1,m⟩ := by
        rw [step,test]
        simp [ANTLocal.IntRAM.read,comparison,ready.divWidth,(Nat.size_pos.mpr positive).ne']
      obtain ⟨mid,round,next,rotated,survive,_⟩ :=
        adaptiveRound_store P (pc+1) a b u L x d stop B m (loopBodyPlaced placed)
          banks ready positive order capacity aLo bLo uLo aHi bHi uHi separate room binary bound
      have back : step P ⟨pc+1+80,mid⟩ = some ⟨pc,mid⟩ := by
        rw [step,show pc+1+80=pc+81 by omega,returnJump]
        simp [ANTLocal.IntRAM.read,comparison]
      have midSafe : StoreBound B mid := by
        obtain ⟨k,_,r,safe⟩ := round
        exact safe k le_rfl _ r
      have reentered := boundedPath_trans (boundedPath_trans (unchangedStep guard bound) round)
        (unchangedStep back midSafe)
      have cycle : BoundedPath P ⟨pc,m⟩ ⟨pc,mid⟩ (actualRoundClock x d) B := by
        apply boundedPath_mono reentered
        dsimp [actualRoundClock]
        omega
      obtain ⟨out,a',b',u',tail,result,cap,endHeap,window⟩ := ih (x%d) smaller u a b d mid rotated
        next smaller.le (by have sz := Nat.size_le_size order;omega)
        uLo aLo bLo uHi aHi bHi survive midSafe
      have eq : Nat.gcd d (x%d) = Nat.gcd x d := by
        rw [Nat.gcd_comm d,←Nat.gcd_rec,Nat.gcd_comm d x]
      rw [euclidMachineClock,dif_neg zero]
      exact ⟨out,a',b',u',boundedPath_trans cycle tail,eq ▸ result,cap,endHeap,window⟩


end ANT.Ch4.AdaptiveDivision.StoreSafety
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

abbrev traceCount := 64
abbrev traceCursor := 65
abbrev traceStart := 66
abbrev traceInitialWidth := 67

/-- Leave a binary work interval below the staged serialized trace. -/
def traceStorage (x : ℕ) : ℕ := 259+1000*(x.size+2)^2

def traceAppendInstructions (sourceReg widthReg pc : ℕ) : Program :=
  [.arithmetic .add (.direct sourceReg) (.constant 0) (.direct 0),
   .arithmetic .add (.direct traceCursor) (.constant 0) (.direct 1),
   .arithmetic .add (.direct widthReg) (.constant 0) (.direct 2),
   .branch .ne (.direct 2) (.constant 0) (pc+5),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
   .arithmetic .add (.constant 0) (.constant 0) (.indirect 1),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .arithmetic .add (.direct 2) (.constant 0) (.indirect 1),
   .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
   .arithmetic .add (.direct 0) (.direct 2) (.direct 2)] ++
    outputCopyInstructions (pc+10) ++
  [.arithmetic .add (.direct 1) (.constant 0) (.direct traceCursor),
   .arithmetic .add (.direct traceCount) (.constant 1) (.direct traceCount)]

def traceAppendBlock (sourceReg widthReg : ℕ) : Block :=
  ⟨17, fun pc => (traceAppendInstructions sourceReg widthReg pc).map Instr.deterministic⟩

theorem traceInteger_length (x : ℕ) :
    (serializeInteger (x:ℤ)).length = 2+bitLength (x:ℤ) := by
  simp [serializeInteger,binaryDigits_width,bitLength]
  omega

set_option maxHeartbeats 1300000 in
-- Keep the bit copy separate from the serialized header and register writes.
theorem traceAppend_run (P : Program) (pc sourceReg widthReg a x c count B : ℕ) (m : Memory)
    (loc : Occurs P pc (traceAppendBlock sourceReg widthReg))
    (sr : 3 ≤ sourceReg) (wr : 3 ≤ widthReg) (sourceLow : 68 ≤ a)
    (source : m sourceReg=(a:ℤ)) (width : m widthReg=(x.size:ℤ))
    (cursor : m traceCursor=(c:ℤ)) (previous : m traceCount=(count:ℤ))
    (digits : PaddedBits m a x) (separate : a+bitLength (x:ℤ) ≤ c)
    (safe : BoundedMemory m B) (room : c+2+bitLength (x:ℤ) ≤ B) (countRoom : count+1 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+17,out⟩ (13+5*bitLength (x:ℤ)) B ∧
      out traceCursor=((c+(serializeInteger (x:ℤ)).length:ℕ):ℤ) ∧
      out traceCount=((count+1:ℕ):ℤ) ∧
      (∀ j < (serializeInteger (x:ℤ)).length, out (c+j) = (serializeInteger (x:ℤ)).getD j 0) ∧
      (∀ k, 3 ≤ k → k ≠ traceCursor → k ≠ traceCount →
        (k<c ∨ c+(serializeInteger (x:ℤ)).length ≤ k) → out k=m k) := by
  let n := (binaryDigits x).length
  have nEq : n=max 1 x.size := binaryDigits_width x
  have qn : n=bitLength (x:ℤ) := by simp [nEq,bitLength]
  have hiC : 68 ≤ c := by omega
  have fetch (i : ℕ) (hi:i<17) : P.getD (pc+i) .halt =
      (traceAppendInstructions sourceReg widthReg pc).getD i .halt := by
    simpa [traceAppendBlock,deterministicCode,List.map_map,Function.comp_def] using
      loc ⟨i,by exact hi⟩
  let m0 := Function.update m 0 (a:ℤ)
  let m1 := Function.update m0 1 (c:ℤ)
  let m2 := Function.update m1 2 (x.size:ℤ)
  let clamped := Function.update m1 2 (n:ℤ)
  let sg := Function.update clamped c 0
  let wptr := Function.update sg 1 ((c+1:ℕ):ℤ)
  let wl := Function.update wptr (c+1) (n:ℤ)
  let dp := Function.update wl 1 ((c+2:ℕ):ℤ)
  let ready := Function.update dp 2 ((a+n:ℕ):ℤ)
  have s0 : Path P ⟨pc,m⟩ ⟨pc+1,m0⟩ 1 := by
    apply path1
    have op : P.getD pc .halt = .arithmetic .add (.direct sourceReg) (.constant 0) (.direct 0) :=
      fetch 0 (by decide)
    rw [step,op]; simp [ANTLocal.IntRAM.read,address,arithmetic,source,m0]
  have s1 : Path P ⟨pc+1,m0⟩ ⟨pc+2,m1⟩ 1 := by
    apply path1
    have op : P.getD (pc+1) .halt = .arithmetic .add (.direct traceCursor) (.constant 0) (.direct 1) :=
      fetch 1 (by decide)
    rw [step,op]; simp [ANTLocal.IntRAM.read,address,arithmetic,traceCursor,m1,m0,cursor]
  have s2 : Path P ⟨pc+2,m1⟩ ⟨pc+3,m2⟩ 1 := by
    apply path1
    have op : P.getD (pc+2) .halt = .arithmetic .add (.direct widthReg) (.constant 0) (.direct 2) :=
      fetch 2 (by decide)
    rw [step,op]
    simp [ANTLocal.IntRAM.read,address,arithmetic,m2,m1,m0,width,
      Function.update_of_ne (by omega : widthReg ≠ 1),Function.update_of_ne (by omega : widthReg ≠ 0)]
  have b0 : BoundedMemory m0 B := safe.write (by simp; omega)
  have b1 : BoundedMemory m1 B := b0.write (by simp; omega)
  have b2 : BoundedMemory m2 B := b1.write (by rw [← width]; exact safe _)
  have bc : BoundedMemory clamped B := b1.write (by simp; omega)
  have test : BoundedPath P ⟨pc+3,m2⟩ ⟨pc+5,clamped⟩ 2 B := by
    have op : P.getD (pc+3) .halt = .branch .ne (.direct 2) (.constant 0) (pc+5) :=
      fetch 3 (by decide)
    by_cases zero : x.size=0
    · have one : n=1 := by simp [nEq,zero]
      have f : Path P ⟨pc+3,m2⟩ ⟨pc+4,m2⟩ 1 := by
        apply path1
        rw [step,op]; simp [ANTLocal.IntRAM.read,comparison,m2,zero]
      have u : Path P ⟨pc+4,m2⟩ ⟨pc+5,clamped⟩ 1 := by
        apply path1
        have op4 : P.getD (pc+4) .halt=.arithmetic .add (.constant 1) (.constant 0) (.direct 2) :=
          fetch 4 (by decide)
        rw [step,op4]; simp [ANTLocal.IntRAM.read,address,arithmetic,m2,clamped,one]
      exact (BoundedPath.single f b2 b2).trans (BoundedPath.single u b2 bc)
    · have eq : n=x.size := nEq.trans (max_eq_right (Nat.pos_of_ne_zero zero))
      have f : Path P ⟨pc+3,m2⟩ ⟨pc+5,clamped⟩ 1 := by
        apply path1
        rw [step,op]; simp [ANTLocal.IntRAM.read,comparison,m2,zero,clamped,eq]
      exact (BoundedPath.single f b2 bc).widen (by decide)
  have clamped1 : clamped 1=(c:ℤ) := by simp [clamped,m1]
  have s5 : Path P ⟨pc+5,clamped⟩ ⟨pc+6,sg⟩ 1 := by
    apply path1
    have op : P.getD (pc+5) .halt = .arithmetic .add (.constant 0) (.constant 0) (.indirect 1) :=
      fetch 5 (by decide)
    rw [step,op]; simp [ANTLocal.IntRAM.read,address,arithmetic,clamped1,sg]
  have sg1 : sg 1=(c:ℤ) := (Function.update_of_ne (by omega : 1 ≠ c) ..).trans clamped1
  have s6 : Path P ⟨pc+6,sg⟩ ⟨pc+7,wptr⟩ 1 := by
    apply path1
    have op : P.getD (pc+6) .halt = .arithmetic .add (.direct 1) (.constant 1) (.direct 1) :=
      fetch 6 (by decide)
    rw [step,op]; simp [ANTLocal.IntRAM.read,address,arithmetic,sg1,wptr]
  have wptr1 : wptr 1=((c+1:ℕ):ℤ) := by simp [wptr]
  have wptr2 : wptr 2=(n:ℤ) := by
    simp [wptr,sg,clamped,Function.update_of_ne (by omega : 2 ≠ c)]
  have s7 : Path P ⟨pc+7,wptr⟩ ⟨pc+8,wl⟩ 1 := by
    apply path1
    have op : P.getD (pc+7) .halt = .arithmetic .add (.direct 2) (.constant 0) (.indirect 1) :=
      fetch 7 (by decide)
    rw [step,op]
    have positive : 0 ≤ (c : ℤ) + 1 := by positivity
    simp [ANTLocal.IntRAM.read,address,arithmetic,wptr1,wptr2,wl,positive]
  have wl1 : wl 1=((c+1:ℕ):ℤ) := (Function.update_of_ne (by omega : 1 ≠ c+1) ..).trans wptr1
  have s8 : Path P ⟨pc+8,wl⟩ ⟨pc+9,dp⟩ 1 := by
    apply path1
    have op : P.getD (pc+8) .halt=.arithmetic .add (.direct 1) (.constant 1) (.direct 1) :=
      fetch 8 (by decide)
    rw [step,op]; simp [ANTLocal.IntRAM.read,address,arithmetic,wl1,dp,Int.add_assoc]
  have dp0 : dp 0=(a:ℤ) := by
    simp [dp,wl,wptr,sg,clamped,m1,m0,
      Function.update_of_ne (by omega : 0 ≠ c),Function.update_of_ne (by omega : 0 ≠ c+1)]
  have dp2 : dp 2=(n:ℤ) := by
    simp [dp,wl,wptr2,Function.update_of_ne (by omega : 2 ≠ c+1)]
  have s9 : Path P ⟨pc+9,dp⟩ ⟨pc+10,ready⟩ 1 := by
    apply path1
    have op : P.getD (pc+9) .halt = .arithmetic .add (.direct 0) (.direct 2) (.direct 2) :=
      fetch 9 (by decide)
    rw [step,op]; simp [ANTLocal.IntRAM.read,address,arithmetic,dp0,dp2,ready]
  have bs : BoundedMemory sg B := bc.write (by simp)
  have bp : BoundedMemory wptr B := bs.write (by simp; omega)
  have bw : BoundedMemory wl B := bp.write (by simp; omega)
  have bd : BoundedMemory dp B := bw.write (by simp; omega)
  have br : BoundedMemory ready B := bd.write (by simp; omega)
  have readyFrame (k:ℕ) (hk:3 ≤ k) (v:k ≠ c) (w:k ≠ c+1) : ready k=m k := by
    simp [ready,dp,wl,wptr,sg,clamped,m1,m0,Function.update_of_ne v,Function.update_of_ne w,
      Function.update_of_ne (by omega:k ≠ 0),Function.update_of_ne (by omega:k ≠ 1),
      Function.update_of_ne (by omega:k ≠ 2)]
  have bits (j:ℕ) (hj:j<n) : ready (a+j)=((binaryDigits x).getD j 0:ℤ) := by
    rw [readyFrame _ (by omega) (by omega) (by omega),binaryDigits_at]
    exact digits j (by omega)
  have copyOp (j:ℕ) (hj:j<5) : P.getD (pc+10+j) .halt =
      (outputCopyInstructions (pc+10)).getD j .halt := by
    have e := fetch (10+j) (by omega)
    rw [Nat.add_assoc]
    exact e.trans (by interval_cases j <;> rfl)
  obtain ⟨copied,copy,copyCursor,copiedBits,copyFrame⟩ :=
    traceCopy_run P (pc+10) a (c+2) n (fun j => ((binaryDigits x).getD j 0:ℤ)) ready
      copyOp (by omega) (by omega) (.inr (by omega))
      (by simpa [ready] using dp0) (by simp [ready,dp]) (by simp [ready]) bits
      B br (by omega) (by omega)
  let recorded := Function.update copied traceCursor ((c+2+n:ℕ):ℤ)
  let out := Function.update recorded traceCount ((count+1:ℕ):ℤ)
  have s15 : Path P ⟨pc+15,copied⟩ ⟨pc+16,recorded⟩ 1 := by
    apply path1
    have op : P.getD (pc+15) .halt=.arithmetic .add (.direct 1) (.constant 0) (.direct traceCursor) :=
      fetch 15 (by decide)
    rw [step,op]; simp [ANTLocal.IntRAM.read,address,arithmetic,copyCursor,recorded]
  have countRead : recorded traceCount=(count:ℤ) := by
    rw [show recorded traceCount=copied traceCount by rfl,
      copyFrame _ (by decide) (.inl (by change 64<c+2;omega)),
      readyFrame _ (by decide) (by change 64 ≠ c;omega) (by change 64 ≠ c+1;omega),previous]
  have s16 : Path P ⟨pc+16,recorded⟩ ⟨pc+17,out⟩ 1 := by
    apply path1
    have op : P.getD (pc+16) .halt =
      .arithmetic .add (.direct traceCount) (.constant 1) (.direct traceCount) :=
      fetch 16 (by decide)
    rw [step,op]; simp [ANTLocal.IntRAM.read,address,arithmetic,countRead,out]
  have brec : BoundedMemory recorded B := copy.output.write (by simp;omega)
  have bout : BoundedMemory out B := brec.write (by simp;omega)
  have boot := ((BoundedPath.single s0 safe b0).trans
    (BoundedPath.single s1 b0 b1)).trans (BoundedPath.single s2 b1 b2)
  have prep := (((((boot.trans test).trans (BoundedPath.single s5 bc bs)).trans
    (BoundedPath.single s6 bs bp)).trans (BoundedPath.single s7 bp bw)).trans
    (BoundedPath.single s8 bw bd)).trans (BoundedPath.single s9 bd br)
  have complete := ((prep.trans (show BoundedPath P ⟨pc+10,ready⟩ ⟨pc+15,copied⟩ _ B by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using copy)).trans
    (BoundedPath.single s15 copy.output brec)).trans (BoundedPath.single s16 brec bout)
  have len : (serializeInteger (x:ℤ)).length=2+n := by rw [traceInteger_length,qn]
  have ser : serializeInteger (x:ℤ) = [0,(n:ℤ)] ++ (binaryDigits x).map Int.ofNat := by
    simp [serializeInteger,n]
  refine ⟨out,complete.widen (by omega),?_,by simp [out],?_,?_⟩
  · simp [out,recorded,len,traceCursor,traceCount,Nat.add_assoc]
  · intro j hj
    have unchanged : out (c+j)=copied (c+j) := by
      simp [out,recorded,traceCount,traceCursor,
        Function.update_of_ne (by omega:c+j ≠ 64),Function.update_of_ne (by omega:c+j ≠ 65)]
    rw [unchanged,ser]
    by_cases soft : j<2
    · interval_cases j
      · rw [copyFrame _ (by omega) (.inl (by omega))]
        simp [ready,dp,wl,wptr,sg,Function.update_of_ne (by omega:c ≠ 0),
          Function.update_of_ne (by omega:c ≠ 1),Function.update_of_ne (by omega:c ≠ 2),
          Function.update_of_ne (by omega:c ≠ c+1)]
      · rw [copyFrame _ (by omega) (.inl (by omega))]
        simp [ready,dp,wl,Function.update_of_ne (by omega:c+1 ≠ 1),
          Function.update_of_ne (by omega:c+1 ≠ 2)]
    · have sub : j-2<n := by omega
      rw [show c+j=c+2+(j-2) by omega,copiedBits _ sub]
      have after : ([0,(n:ℤ)] : List ℤ).length ≤ j := by simp; omega
      conv_rhs => rw [List.getD_eq_getElem?_getD,List.getElem?_append_right after]
      change _ = ((binaryDigits x).map Int.ofNat)[j-2]?.getD 0
      simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem sub,
        Option.map_some,Option.getD_some]
      rfl
  · intro k hk nc np h
    rw [len] at h
    have fc : k<c+2 ∨ c+2+n ≤ k := by omega
    rw [show out k=copied k by simp [out,recorded,Function.update_of_ne nc,Function.update_of_ne np],
      copyFrame k (by omega) fc,readyFrame k hk (by omega) (by omega)]

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def traceRows (x d : ℕ) : List ℤ := (Euclid.trace x d).map fun row => (row.r : ℤ)

def traceWords (x d : ℕ) : List ℤ := (traceRows x d).flatMap serializeInteger

theorem traceRows_zero (x : ℕ) : traceRows x 0 = [(x:ℤ),0] := by
  rw [traceRows,Euclid.trace]
  rfl

theorem traceRows_step (x d : ℕ) (nonzero : d ≠ 0) :
    traceRows x d = (x:ℤ)::traceRows d (x%d) := by
  rw [traceRows,Euclid.trace,dif_neg nonzero,List.map_cons,List.map_map]
  rfl

theorem traceWords_zero (x : ℕ) :
    traceWords x 0 = serializeInteger (x:ℤ) ++ serializeInteger 0 := by
  rw [traceWords,traceRows_zero]
  simp

theorem traceWords_step (x d : ℕ) (nonzero : d ≠ 0) :
    traceWords x d = serializeInteger (x:ℤ) ++ traceWords d (x%d) := by
  rw [traceWords,traceRows_step x d nonzero]
  rfl

theorem traceWords_first (x d : ℕ) (positive : 0 < x) :
    traceWords x d = 0::(x.size:ℤ)::(traceWords x d).drop 2 := by
  have hx : (binaryDigits x).length = x.size :=
    (binaryDigits_width x).trans (max_eq_right (Nat.size_pos.mpr positive))
  have head : serializeInteger (x:ℤ) =
      0::(x.size:ℤ)::(binaryDigits x).map Int.ofNat := by
    simp [serializeInteger,hx]
  by_cases hz : d = 0
  · subst d; rw [traceWords_zero,head]; rfl
  · rw [traceWords_step x d hz,head]; rfl

theorem traceWords_drop_length (x d : ℕ) (positive : 0 < x) :
    (traceWords x d).length = 2 + ((traceWords x d).drop 2).length := by
  have h := congrArg List.length (traceWords_first x d positive)
  simp only [List.length_cons] at h
  omega

theorem traceWords_header (x d : ℕ) (positive : 0 < x) :
    serialize (traceRows x d) =
      ((traceRows x d).length:ℤ)::0::(x.size:ℤ)::(traceWords x d).drop 2 := by
  unfold serialize
  change ((traceRows x d).length:ℤ)::traceWords x d = _
  exact congrArg (fun words => ((traceRows x d).length:ℤ)::words) (traceWords_first x d positive)

theorem traceRows_count_le_words (rows : List ℤ) :
    rows.length ≤ (rows.flatMap serializeInteger).length := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    have one : 1 ≤ (serializeInteger x).length := by simp [serializeInteger]
    simp only [List.flatMap_cons,List.length_cons,List.length_append]
    omega

theorem traceInteger_cost_le (x d : ℕ) (positive : 0 < d) (order : d ≤ x) :
    (serializeInteger (x:ℤ)).length ≤ actualRoundClock x d := by
  let w := d.size+1
  let t := x.size-d.size+1
  have hsize := Nat.size_le_size order
  have part : x.size+2 = w+t := by dsimp [w,t]; omega
  have wx : bitLength (x:ℤ) = x.size := by
    simp only [bitLength,Int.natAbs_natCast]
    exact max_eq_right (Nat.size_pos.mpr (positive.trans_le order))
  have comm : t * (20+32*w) = 20*t + 32*(t*w) := by ring
  rw [traceInteger_length,wx]
  change 2+x.size ≤ 22+13*w+t*(20+32*w)
  rw [comm]
  omega

theorem traceWords_length_le (x d : ℕ) (order : d ≤ x) :
    (traceWords x d).length ≤ euclidMachineClock x d + bitLength (x:ℤ) + 4 := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases zero : d=0
    · subst d
      rw [traceWords_zero,List.length_append,traceInteger_length,euclidMachineClock,dif_pos rfl]
      simp [serializeInteger,binaryDigits]
      omega
    · have pos := Nat.pos_of_ne_zero zero
      have hlt := Nat.mod_lt x pos
      have next := ih (x%d) hlt d hlt.le
      have mono : bitLength (d:ℤ) ≤ bitLength (x:ℤ) := by
        simpa only [bitLength,Int.natAbs_natCast] using
          (max_le_max le_rfl (Nat.size_le_size order) : max 1 d.size ≤ max 1 x.size)
      have now := traceInteger_cost_le x d pos order
      rw [traceWords_step x d zero,List.length_append,euclidMachineClock,dif_neg zero]
      omega

/-- Registers 64 through 67 hold the staged row layout across the physical Euclidean loop. -/
structure TraceBuffer (m : Memory) (base width : ℕ) (rows : List ℤ) : Prop where
  count : m traceCount = (rows.length:ℤ)
  cursor : m traceCursor = ((base+(rows.flatMap serializeInteger).length : ℕ):ℤ)
  start : m traceStart = (base:ℤ)
  firstWidth : m traceInitialWidth = (width:ℤ)
  data : ∀ j < (rows.flatMap serializeInteger).length,
    m (base+j) = (rows.flatMap serializeInteger).getD j 0

theorem TraceBuffer.framed {m z : Memory} {base width : ℕ} {rows : List ℤ}
    (state : TraceBuffer m base width rows) (above : 68 ≤ base)
    (same : ∀ k, 64 ≤ k → z k=m k) : TraceBuffer z base width rows := by
  exact ⟨(same _ (by decide)).trans state.count,(same _ (by decide)).trans state.cursor,
    (same _ (by decide)).trans state.start,(same _ (by decide)).trans state.firstWidth,
    fun j hj => (same _ (by omega)).trans (state.data j hj)⟩

theorem TraceBuffer.appended {m z : Memory} {base width : ℕ} {rows : List ℤ} {x : ℕ}
    (state : TraceBuffer m base width rows) (above : 68 ≤ base)
    (newCount : z traceCount = ((rows.length+1 : ℕ):ℤ))
    (newCursor : z traceCursor =
      ((base+(rows.flatMap serializeInteger).length+(serializeInteger (x:ℤ)).length:ℕ):ℤ))
    (words : ∀ j < (serializeInteger (x:ℤ)).length,
      z (base+(rows.flatMap serializeInteger).length+j) = (serializeInteger (x:ℤ)).getD j 0)
    (frame : ∀ k, 3 ≤ k → k ≠ traceCursor → k ≠ traceCount →
      (k<base+(rows.flatMap serializeInteger).length ∨
        base+(rows.flatMap serializeInteger).length+(serializeInteger (x:ℤ)).length ≤ k) → z k=m k) :
    TraceBuffer z base width (rows ++ [(x:ℤ)]) := by
  let before := rows.flatMap serializeInteger
  let word := serializeInteger (x:ℤ)
  have app : (rows ++ [(x:ℤ)]).flatMap serializeInteger = before ++ word := by
    simp [before,word]
  refine ⟨by simpa using newCount,?_,?_,?_,?_⟩
  · rw [app,List.length_append,←Nat.add_assoc]
    exact newCursor
  · rw [frame _ (by decide) (by decide) (by decide) (.inl (by change 66 < _;omega))]
    exact state.start
  · rw [frame _ (by decide) (by decide) (by decide) (.inl (by change 67 < _;omega))]
    exact state.firstWidth
  · rw [app]
    intro j hj
    by_cases keep : j<before.length
    · have low : base+j < base+(rows.flatMap serializeInteger).length := Nat.add_lt_add_left keep base
      rw [frame _ (by omega) (by change base+j ≠ 65;omega) (by change base+j ≠ 64;omega)
        (.inl low),List.getD_eq_getElem?_getD,List.getElem?_append_left keep]
      exact state.data j keep
    · rw [List.length_append] at hj
      have len : j-before.length<word.length := by omega
      rw [show base+j=base+before.length+(j-before.length) by omega,words _ len]
      conv_rhs => rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
      rfl

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def traceFinishInstructions (pc : ℕ) : Program :=
  [.arithmetic .add (.direct traceCursor) (.constant 0) (.direct 0),
   .arithmetic .add (.direct traceCount) (.constant 0) (.indirect 0),
   .arithmetic .add (.direct 0) (.constant 1) (.direct 0),
   .arithmetic .add (.direct traceInitialWidth) (.constant 0) (.indirect 0),
   .arithmetic .add (.direct traceStart) (.constant 2) (.direct 0),
   .arithmetic .add (.constant 3) (.constant 0) (.direct 1),
   .arithmetic .add (.direct traceCursor) (.constant 0) (.direct 2)] ++
    outputCopyInstructions (pc + 7) ++
  [.arithmetic .add (.indirect 2) (.constant 0) (.direct 0),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 1),
   .arithmetic .add (.direct 2) (.constant 1) (.direct 2),
   .arithmetic .add (.indirect 2) (.constant 0) (.direct 2)]

def traceFinishBlock : Block :=
  ⟨16,fun pc => (traceFinishInstructions pc).map Instr.deterministic⟩

private theorem added {P : Program} {pc : ℕ} {m : Memory} {a b : ℤ}
    {l r : Operand} {w : Destination} {j : ℕ}
    (h : P.getD pc .halt = .arithmetic .add l r w) (hl : ANTLocal.IntRAM.read m l = some a)
    (hr : ANTLocal.IntRAM.read m r = some b) (hw : address m w = some j) :
    Path P ⟨pc,m⟩ ⟨pc+1,Function.update m j (a+b)⟩ 1 := by
  apply path1
  rw [step,h]
  change (do
    let left ← ANTLocal.IntRAM.read m l
    let right ← ANTLocal.IntRAM.read m r
    let value ← arithmetic .add left right
    let index ← address m w
    pure (⟨pc+1,Function.update m index value⟩ : State)) = _
  rw [hl,hr,hw]
  rfl

private theorem read_at_pointer {m : Memory} {reg j : ℕ} (p : m reg=(j:ℤ)) :
    ANTLocal.IntRAM.read m (.indirect reg) = some (m j) := by
  rw [ANTLocal.IntRAM.read,p,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]

private theorem address_at_pointer {m : Memory} {reg j : ℕ} (p : m reg=(j:ℤ)) :
    address m (.indirect reg) = some j := by
  rw [address,p,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]

set_option maxHeartbeats 1100000 in
-- The count and first width must remain accessible when the output and staging tape overlap.
theorem traceFinish_run (P : Program) (pc base count width B : ℕ) (tail : List ℤ) (m : Memory)
    (loc : Occurs P pc traceFinishBlock) (above : 68 ≤ base)
    (start : m traceStart=(base:ℤ)) (size : m traceCount=(count:ℤ))
    (firstWidth : m traceInitialWidth=(width:ℤ))
    (cursor : m traceCursor=((base+2+tail.length:ℕ):ℤ))
    (words : ∀ j<tail.length, m (base+2+j)=tail.getD j 0)
    (safe : BoundedMemory m B) (room : base+2+tail.length+1 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+16,out⟩ (12+5*tail.length) B ∧
      ∀ j < 3+tail.length, out j=((count:ℤ)::0::(width:ℤ)::tail).getD j 0 := by
  let cursorVal := base+2+tail.length
  let m0 := Function.update m 0 (cursorVal:ℤ)
  let m1 := Function.update m0 cursorVal (count:ℤ)
  let m2 := Function.update m1 0 ((cursorVal+1:ℕ):ℤ)
  let m3 := Function.update m2 (cursorVal+1) (width:ℤ)
  let m4 := Function.update m3 0 ((base+2:ℕ):ℤ)
  let m5 := Function.update m4 1 3
  let m6 := Function.update m5 2 (cursorVal:ℤ)
  have big : 68 ≤ cursorVal := by dsimp [cursorVal]; omega
  have get (i : ℕ) (hi : i<16) : P.getD (pc+i) .halt =
      (traceFinishInstructions pc).getD i .halt := by
    simpa [traceFinishBlock,deterministicCode,List.map_map,Function.comp_def] using loc ⟨i,by exact hi⟩
  have h0 : Path P ⟨pc,m⟩ ⟨pc+1,m0⟩ 1 := by
    have op : P.getD pc .halt=.arithmetic .add (.direct traceCursor) (.constant 0) (.direct 0) :=
      get 0 (by decide)
    simpa only [m0,Int.add_zero] using
      (added op (m:=m) (a:=(cursorVal:ℤ)) (b:=0) (by exact congrArg some cursor) rfl (by rfl))
  have h1 : Path P ⟨pc+1,m0⟩ ⟨pc+2,m1⟩ 1 := by
    have op : P.getD (pc+1) .halt =
        .arithmetic .add (.direct traceCount) (.constant 0) (.indirect 0) := get 1 (by decide)
    have hc : m0 traceCount=(count:ℤ) := by simp [m0,traceCount,size]
    simpa only [m1,Int.add_zero,Nat.add_assoc] using
      (added op (m:=m0) (a:=(count:ℤ)) (b:=0) (congrArg some hc) rfl
        (address_at_pointer (by simp [m0])))
  have h2 : Path P ⟨pc+2,m1⟩ ⟨pc+3,m2⟩ 1 := by
    have op : P.getD (pc+2) .halt=.arithmetic .add (.direct 0) (.constant 1) (.direct 0) :=
      get 2 (by decide)
    have eq : m1 0=(cursorVal:ℤ) := by
      simp [m1,m0,Function.update_of_ne (by omega:0 ≠ cursorVal)]
    simpa only [m2,Nat.cast_add,Nat.cast_one,Nat.add_assoc] using
      (added op (m:=m1) (b:=1) (congrArg some eq) rfl (by rfl))
  have h3 : Path P ⟨pc+3,m2⟩ ⟨pc+4,m3⟩ 1 := by
    have op : P.getD (pc+3) .halt =
        .arithmetic .add (.direct traceInitialWidth) (.constant 0) (.indirect 0) := get 3 (by decide)
    have eq : m2 traceInitialWidth=(width:ℤ) := by
      simp [m2,m1,m0,traceInitialWidth,firstWidth,Function.update_of_ne (by omega:67 ≠ cursorVal)]
    simpa only [m3,Int.add_zero,Nat.add_assoc] using
      (added op (m:=m2) (b:=0) (congrArg some eq) rfl
        (address_at_pointer (by simp [m2])))
  have h4 : Path P ⟨pc+4,m3⟩ ⟨pc+5,m4⟩ 1 := by
    have op : P.getD (pc+4) .halt=.arithmetic .add (.direct traceStart) (.constant 2) (.direct 0) :=
      get 4 (by decide)
    have eq : m3 traceStart=(base:ℤ) := by
      simp [m3,m2,m1,m0,traceStart,start,Function.update_of_ne (by omega:66 ≠ cursorVal),
        Function.update_of_ne (by omega:66 ≠ cursorVal+1)]
    simpa only [m4,Nat.cast_add,Nat.cast_ofNat,Nat.add_assoc] using
      (added op (m:=m3) (b:=2) (congrArg some eq) rfl (by rfl))
  have h5 : Path P ⟨pc+5,m4⟩ ⟨pc+6,m5⟩ 1 := by
    have op : P.getD (pc+5) .halt=.arithmetic .add (.constant 3) (.constant 0) (.direct 1) :=
      get 5 (by decide)
    simpa only [m5,Int.add_zero,Nat.add_assoc] using
      (added op (m:=m4) (a:=3) (b:=0) (by rfl) (by rfl) (by rfl))
  have h6 : Path P ⟨pc+6,m5⟩ ⟨pc+7,m6⟩ 1 := by
    have op : P.getD (pc+6) .halt=.arithmetic .add (.direct traceCursor) (.constant 0) (.direct 2) :=
      get 6 (by decide)
    have eq : m5 traceCursor=(cursorVal:ℤ) := by
      simp [m5,m4,m3,m2,m1,m0,traceCursor,cursor,
        Function.update_of_ne (by omega:65 ≠ cursorVal),Function.update_of_ne (by omega:65 ≠ cursorVal+1),
        cursorVal]
    simpa only [m6,Int.add_zero,Nat.add_assoc] using
      (added op (m:=m5) (b:=0) (congrArg some eq) rfl (by rfl))
  have s0 : BoundedMemory m0 B := safe.write (by simp [cursorVal]; omega)
  have s1 : BoundedMemory m1 B := s0.write (by rw [← size]; exact safe _)
  have s2 : BoundedMemory m2 B := s1.write (by simp [cursorVal]; omega)
  have s3 : BoundedMemory m3 B := s2.write (by rw [← firstWidth]; exact safe _)
  have s4 : BoundedMemory m4 B := s3.write (by simp; omega)
  have s5 : BoundedMemory m5 B := s4.write (by norm_num; omega)
  have s6 : BoundedMemory m6 B := s5.write (by simp [cursorVal]; omega)
  have fetch (j : ℕ) (hj : j<5) : P.getD (pc+7+j) .halt =
      (outputCopyInstructions (pc+7)).getD j .halt := by
    have e := get (7+j) (by omega)
    rw [Nat.add_assoc]
    exact e.trans (by interval_cases j <;> rfl)
  have data (j : ℕ) (hj : j<tail.length) : m6 (base+2+j)=tail.getD j 0 := by
    rw [← words j hj]
    simp [m6,m5,m4,m3,m2,m1,m0,
      Function.update_of_ne (by omega:base+2+j ≠ 2),Function.update_of_ne (by omega:base+2+j ≠ 1),
      Function.update_of_ne (by omega:base+2+j ≠ 0),
      Function.update_of_ne (by dsimp [cursorVal];omega:base+2+j ≠ cursorVal),
      Function.update_of_ne (by dsimp [cursorVal];omega:base+2+j ≠ cursorVal+1)]
  obtain ⟨copied,copy,_,digits,frame⟩ :=
    traceCopy_run P (pc+7) (base+2) 3 tail.length (fun j => tail.getD j 0) m6
      fetch (by omega) (by decide) (.inl (by omega)) (by simp [m6,m5,m4]) (by simp [m6,m5])
      (by simp [m6,cursorVal]) data B s6 (by omega) (by omega)
  have ptr0 : copied 2=(cursorVal:ℤ) := (frame 2 (by decide) (.inl (by decide))).trans (by simp [m6])
  have wordCount : copied cursorVal=(count:ℤ) := by
    rw [frame _ (by omega) (.inr (by dsimp [cursorVal];omega))]
    simp [m6,m5,m4,m3,m2,m1,Function.update_of_ne (by omega:cursorVal ≠ 0),
      Function.update_of_ne (by omega:cursorVal ≠ 1),Function.update_of_ne (by omega:cursorVal ≠ 2),
      Function.update_of_ne (by omega:cursorVal ≠ cursorVal+1)]
  have wordWidth : copied (cursorVal+1)=(width:ℤ) := by
    rw [frame _ (by omega) (.inr (by dsimp [cursorVal];omega))]
    simp [m6,m5,m4,m3,Function.update_of_ne (by omega:cursorVal+1 ≠ 0),
      Function.update_of_ne (by omega:cursorVal+1 ≠ 1),Function.update_of_ne (by omega:cursorVal+1 ≠ 2)]
  let o0 := Function.update copied 0 (count:ℤ)
  let o1 := Function.update o0 1 0
  let o2 := Function.update o1 2 ((cursorVal+1:ℕ):ℤ)
  let out := Function.update o2 2 (width:ℤ)
  have o12 : Path P ⟨pc+12,copied⟩ ⟨pc+13,o0⟩ 1 := by
    have op : P.getD (pc+12) .halt=.arithmetic .add (.indirect 2) (.constant 0) (.direct 0) :=
      get 12 (by decide)
    simpa only [o0,Int.add_zero,Nat.add_assoc] using
      (added op (m:=copied) (b:=0) ((read_at_pointer ptr0).trans (congrArg some wordCount)) rfl (by rfl))
  have o13 : Path P ⟨pc+13,o0⟩ ⟨pc+14,o1⟩ 1 := by
    have op : P.getD (pc+13) .halt=.arithmetic .add (.constant 0) (.constant 0) (.direct 1) :=
      get 13 (by decide)
    exact added op (a:=0) (b:=0) rfl rfl rfl
  have o14 : Path P ⟨pc+14,o1⟩ ⟨pc+15,o2⟩ 1 := by
    have op : P.getD (pc+14) .halt=.arithmetic .add (.direct 2) (.constant 1) (.direct 2) :=
      get 14 (by decide)
    have eq : o1 2=(cursorVal:ℤ) := by simp [o1,o0,ptr0]
    simpa only [o2,Nat.cast_add,Nat.cast_one,Nat.add_assoc] using
      (added op (m:=o1) (b:=1) (congrArg some eq) rfl (by rfl))
  have o15 : Path P ⟨pc+15,o2⟩ ⟨pc+16,out⟩ 1 := by
    have op : P.getD (pc+15) .halt=.arithmetic .add (.indirect 2) (.constant 0) (.direct 2) :=
      get 15 (by decide)
    have ptr : o2 2=((cursorVal+1:ℕ):ℤ) := by simp [o2]
    have eq : o2 (cursorVal+1)=(width:ℤ) := by
      simp [o2,o1,o0,Function.update_of_ne (by omega:cursorVal+1 ≠ 2),
        Function.update_of_ne (by omega:cursorVal+1 ≠ 1),Function.update_of_ne (by omega:cursorVal+1 ≠ 0),wordWidth]
    simpa only [out,Int.add_zero,Nat.add_assoc] using
      (added op (m:=o2) (b:=0) ((read_at_pointer ptr).trans (congrArg some eq)) rfl (by rfl))
  have so0 : BoundedMemory o0 B := copy.output.write (by rw [← size]; exact safe _)
  have so1 : BoundedMemory o1 B := so0.write (by simp)
  have so2 : BoundedMemory o2 B := so1.write (by simp [cursorVal]; omega)
  have sout : BoundedMemory out B := so2.write (by rw [← firstWidth]; exact safe _)
  have boot := ((((((BoundedPath.single h0 safe s0).trans (BoundedPath.single h1 s0 s1)).trans
    (BoundedPath.single h2 s1 s2)).trans (BoundedPath.single h3 s2 s3)).trans
    (BoundedPath.single h4 s3 s4)).trans (BoundedPath.single h5 s4 s5)).trans
    (BoundedPath.single h6 s5 s6)
  have mid : BoundedPath P ⟨pc+7,m6⟩ ⟨pc+12,copied⟩ (1+5*tail.length) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using copy
  have endp := (((BoundedPath.single o12 copy.output so0).trans
    (BoundedPath.single o13 so0 so1)).trans (BoundedPath.single o14 so1 so2)).trans
    (BoundedPath.single o15 so2 sout)
  refine ⟨out,((boot.trans mid).trans endp).widen (by omega),?_⟩
  intro j hj
  by_cases leading : j<3
  · interval_cases j <;> simp [out,o2,o1,o0]
  · have tailIdx : j-3<tail.length := by omega
    have same : 3+(j-3)=j := by omega
    have value := digits _ tailIdx
    rw [same] at value
    have kept : out j = copied j := by
      simp only [out,o2,o1,o0,Function.update_of_ne (by omega:j ≠ 0),
        Function.update_of_ne (by omega:j ≠ 1),Function.update_of_ne (by omega:j ≠ 2)]
    rw [kept,value]
    conv_rhs => rw [← same]
    rw [Nat.add_comm 3 (j-3)]
    rfl

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM

theorem traceStorage_spaced (x : ℕ) :
    264 + 5*(x.size+2) < traceStorage x := by
  let L := x.size+2
  have hL : 2 ≤ L := by dsimp [L]; omega
  have growth : L ≤ L^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left L (show 1 ≤ L by omega)
  change 264+5*L < 259+1000*L^2
  omega

theorem traceStorage_room (x d n : ℕ) (order : d ≤ x) (upper : bitLength (x:ℤ)+2 ≤ n) :
    traceStorage x + (traceWords x d).length+1 ≤ 4096*n^2 := by
  have low : 1 ≤ n := by omega
  have xSize : x.size ≤ bitLength (x:ℤ) := by
    simp only [bitLength,Int.natAbs_natCast]
    exact Nat.le_max_right _ _
  have width : bitLength (d:ℤ) ≤ bitLength (x:ℤ) := by
    simp only [bitLength,Int.natAbs_natCast]
    exact max_le_max le_rfl (Nat.size_le_size order)
  have product : bitLength (x:ℤ)*bitLength (d:ℤ) ≤ n^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have square : (x.size+2)^2 ≤ n^2 := by
    simp only [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have gain : n ≤ n^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left n low
  have constant : 1 ≤ n^2 := low.trans gain
  have clock := euclidMachineClock_le x d order
  rw [Nat.mul_assoc] at clock
  have length := traceWords_length_le x d order
  unfold traceStorage
  omega

theorem traceLoop_present_ticks_le (x d : ℕ) (order : d ≤ x) :
    euclidMachineClock x d + 20*(traceWords x d).length + 14 ≤
      17000*bitLength (x:ℤ)*bitLength (d:ℤ) := by
  have xPos : 1 ≤ bitLength (x:ℤ) := Nat.le_max_left _ _
  have dPos : 1 ≤ bitLength (d:ℤ) := Nat.le_max_left _ _
  have xLe : bitLength (x:ℤ) ≤ bitLength (x:ℤ)*bitLength (d:ℤ) := by
    simpa using Nat.mul_le_mul_left (bitLength (x:ℤ)) dPos
  have pos := xPos.trans xLe
  have hc := euclidMachineClock_le x d order
  have hl := traceWords_length_le x d order
  rw [Nat.mul_assoc] at hc ⊢
  omega

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

abbrev traceAppendNum := traceAppendBlock scanNumerator numeratorWidth
abbrev traceAppendDiv := traceAppendBlock scanDivisor divisorWidth

def traceLoopBlock : Block :=
  ⟨133, fun pc =>
    [.deterministic (.branch .eq (.direct divisorWidth) (.constant 0) (pc+99))] ++
    traceAppendNum.emit (pc+1) ++ adaptiveRoundBlock.emit (pc+18) ++ [jump pc] ++
    traceAppendNum.emit (pc+99) ++ traceAppendDiv.emit (pc+116)⟩

structure TraceLoopPlacement (P : Program) (pc : ℕ) : Prop where
  guard : P.getD pc .halt = .branch .eq (.direct divisorWidth) (.constant 0) (pc+99)
  appendRound : Occurs P (pc+1) traceAppendNum
  divide : Occurs P (pc+18) adaptiveRoundBlock
  again : P.getD (pc+98) .halt=.branch .eq (.constant 0) (.constant 0) pc
  appendLast : Occurs P (pc+99) traceAppendNum
  appendZero : Occurs P (pc+116) traceAppendDiv

private theorem traceSlice {P : Program} {pc off : ℕ} {outer inside : Block}
    (here : Occurs P pc outer) (pre post : Program) (width : pre.length=off)
    (layout : deterministicCode (outer.emit pc) =
      pre ++ deterministicCode (inside.emit (pc+off)) ++ post)
    (actual : (deterministicCode (inside.emit (pc+off))).length=inside.length)
    (range : off+inside.length ≤ outer.length) : Occurs P (pc+off) inside := by
  intro i
  have idx : off+i.val<outer.length := by have z := i.isLt; omega
  have h := here ⟨off+i.val,idx⟩
  change P.getD (pc+(off+i.val)) .halt = (deterministicCode (outer.emit pc)).getD (off+i.val) .halt at h
  conv_rhs at h =>
    rw [layout,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      width,Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [actual]; exact i.isLt),
      ← List.getD_eq_getElem?_getD]
  simpa only [Nat.add_assoc] using h

set_option maxHeartbeats 1000000 in
-- Isolate the real placed arithmetic round without unfolding its machine proof.
theorem traceLoop_placement {P : Program} {pc : ℕ}
    (here : Occurs P pc traceLoopBlock) : TraceLoopPlacement P pc := by
  let g : Program := [.branch .eq (.direct divisorWidth) (.constant 0) (pc+99)]
  let pre := deterministicCode (traceAppendNum.emit (pc+1))
  let divi := deterministicCode (adaptiveRoundBlock.emit (pc+18))
  let jmp : Program := [.branch .eq (.constant 0) (.constant 0) pc]
  let last := deterministicCode (traceAppendNum.emit (pc+99))
  let zero := deterministicCode (traceAppendDiv.emit (pc+116))
  have text : deterministicCode (traceLoopBlock.emit pc) = g ++ pre ++ divi ++ jmp ++ last ++ zero := by
    simp only [traceLoopBlock,deterministicCode,List.map_append]
    rfl
  have gLen : g.length=1 := rfl
  have preLen : pre.length=17 := rfl
  have divLen : divi.length=80 := rfl
  have jmpLen : jmp.length=1 := rfl
  have lastLen : last.length=17 := rfl
  have zeroLen : zero.length=17 := rfl
  have guardLine := here ⟨0,by change 0<133;decide⟩
  change P.getD pc .halt=(deterministicCode (traceLoopBlock.emit pc)).getD 0 .halt at guardLine
  rw [text] at guardLine
  have backLine := here ⟨98,by change 98<133;decide⟩
  change P.getD (pc+98) .halt=(deterministicCode (traceLoopBlock.emit pc)).getD 98 .halt at backLine
  have prefixLen : (g++pre++divi).length=98 := by
    simp only [List.length_append,gLen,preLen,divLen]
  have backText : deterministicCode (traceLoopBlock.emit pc) =
      (g++pre++divi)++(jmp++last++zero) := by
    rw [text]; simp only [List.append_assoc]
  rw [backText] at backLine
  conv_rhs at backLine =>
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [prefixLen]),prefixLen]
  refine ⟨guardLine,?_,?_,backLine,?_,?_⟩
  · exact traceSlice (off:=1) (inside:=traceAppendNum) here g (divi++jmp++last++zero)
      gLen (by rw [text];simp only [pre,List.append_assoc]) preLen (by change 18≤133;decide)
  · exact traceSlice (off:=18) (inside:=adaptiveRoundBlock) here (g++pre) (jmp++last++zero)
      (by simp only [List.length_append,gLen,preLen])
      (by rw [text];simp only [divi,List.append_assoc]) divLen (by change 98≤133;decide)
  · exact traceSlice (off:=99) (inside:=traceAppendNum) here (g++pre++divi++jmp) zero
      (by simp only [List.length_append,gLen,preLen,divLen,jmpLen])
      (by rw [text]) lastLen (by change 116≤133;decide)
  · exact traceSlice (off:=116) (inside:=traceAppendDiv) here (g++pre++divi++jmp++last) []
      (by simp only [List.length_append,gLen,preLen,divLen,jmpLen,lastLen])
      (by rw [text,List.append_nil]) zeroLen (by change 133≤133;decide)

def TraceBinary (base : ℕ) (m : Memory) : Prop :=
  ∀ k, 259 ≤ k → k<base → 0 ≤ m k ∧ m k ≤ 1

/-- The unchanged division round, with polynomially bounded intermediate words. -/
def TraceRoundSafe (P : Program) (pc L base B : ℕ) : Prop :=
  ∀ a b u x d m, TripleBanks a b u L → RoundReady m a b u x d →
    0<d → d ≤ x → x.size+2 ≤ L →
    259 ≤ a → 259 ≤ b → 259 ≤ u →
    a ≤ 259+2*L → b ≤ 259+2*L → u ≤ 259+2*L →
    TraceBinary base m → BoundedMemory m B →
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+80,out⟩ (actualRoundClock x d) B ∧
      RoundReady out u a b d (x%d) ∧ TripleBanks u a b L ∧ TraceBinary base out ∧
      (∀ k, 64 ≤ k → (k<a ∨ a+L ≤ k) → out k=m k)

private theorem traceAppend_checkpoint (P : Program) (pc a b u L x d base w B : ℕ) (m : Memory)
    (past : List ℤ) (useDiv : Bool)
    (placed : Occurs P pc (if useDiv then traceAppendDiv else traceAppendNum))
    (banks : TripleBanks a b u L) (ready : RoundReady m a b u x d)
    (order : d ≤ x) (capacity : x.size+2 ≤ L)
    (bLow : 259 ≤ b) (uLow : 259 ≤ u)
    (aHigh : a+L ≤ base) (bHigh : b+L ≤ base) (uHigh : u+L ≤ base)
    (stage : 259 ≤ base) (buffer : TraceBuffer m base w past)
    (binary : TraceBinary base m) (bounded : BoundedMemory m B)
    (available : base+((past++[((if useDiv then d else x : ℕ) : ℤ)]).flatMap serializeInteger).length ≤ B) :
    let value := if useDiv then d else x
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+17,out⟩ (13+5*bitLength (value:ℤ)) B ∧
      RoundReady out a b u x d ∧ TraceBuffer out base w (past++[(value:ℤ)]) ∧
      TraceBinary base out := by
  let value := if useDiv then d else x
  let bank := if useDiv then b else u
  let sourceReg := if useDiv then scanDivisor else scanNumerator
  let widthReg := if useDiv then divisorWidth else numeratorWidth
  let cursor := base+(past.flatMap serializeInteger).length
  have hv : value ≤ x := by cases useDiv <;> simp [value,order]
  have bits : PaddedBits m bank value := by cases useDiv <;> first | exact ready.numerator | exact ready.divisor
  have ptr : m sourceReg=(bank:ℤ) := by cases useDiv <;> first | exact ready.numPtr | exact ready.divPtr
  have hdr : m widthReg=(value.size:ℤ) := by cases useDiv <;> first | exact ready.numWidth | exact ready.divWidth
  have sourceLow : 68 ≤ bank := by cases useDiv <;> simp [bank] <;> omega
  have sourceHi : bank+L ≤ base := by cases useDiv <;> simp [bank, bHigh, uHigh]
  have widthFits : bitLength (value:ℤ) ≤ L := by
    simp only [bitLength,Int.natAbs_natCast]
    have ws := Nat.size_le_size hv
    omega
  change base+((past++[(value:ℤ)]).flatMap serializeInteger).length ≤ B at available
  have room : cursor+2+bitLength (value:ℤ) ≤ B := by
    simpa only [cursor,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,traceInteger_length,Nat.add_assoc] using available
  have countRoom : past.length+1 ≤ B := by
    have t := traceRows_count_le_words (past++[(value:ℤ)])
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at t
    omega
  have appendOcc : Occurs P pc (traceAppendBlock sourceReg widthReg) := by cases useDiv <;> exact placed
  obtain ⟨out,path,cursorEq,count,data,frame⟩ := traceAppend_run P pc sourceReg widthReg bank value
    cursor past.length B m appendOcc (by cases useDiv <;> decide) (by cases useDiv <;> decide)
    sourceLow ptr hdr buffer.cursor buffer.count bits (by omega) bounded (by omega) countRoom
  have before (k : ℕ) (low : 3 ≤ k) (a : k ≠ traceCount) (b : k ≠ traceCursor) (h : k<base) :
      out k=m k := frame k low b a (.inl (by dsimp [cursor];omega))
  have xCap := capacity
  have dCap : d.size+2 ≤ L := by have := Nat.size_le_size order; omega
  have sameBits (k v : ℕ) (small : v.size+2 ≤ L) (low : 259 ≤ k) (high : k+L ≤ base)
      (word : PaddedBits m k v) : PaddedBits out k v := by
    intro j hj
    exact (before _ (by omega) (by change k+j ≠ 64;omega)
      (by change k+j ≠ 65;omega) (by omega)).trans (word j hj)
  refine ⟨out,path,⟨?_,?_,?_,?_,?_,sameBits u x xCap uLow uHigh ready.numerator,
    sameBits b d dCap bLow bHigh ready.divisor⟩,
    buffer.appended (x:=value) (by omega) count cursorEq data frame,?_⟩
  · rw [before _ (by decide) (by decide) (by decide) (by change 32<base;omega),ready.remPtr]
  · rw [before _ (by decide) (by decide) (by decide) (by change 33<base;omega),ready.divPtr]
  · rw [before _ (by decide) (by decide) (by decide) (by change 34<base;omega),ready.numPtr]
  · rw [before _ (by decide) (by decide) (by decide) (by change 40<base;omega),ready.numWidth]
  · rw [before _ (by decide) (by decide) (by decide) (by change 41<base;omega),ready.divWidth]
  · intro k lo hi
    rw [before k (by omega) (by change k ≠ 64;omega) (by change k ≠ 65;omega) hi]
    exact binary k lo hi

def traceLoopTicks (x d : ℕ) : ℕ :=
  euclidMachineClock x d + 15*(traceWords x d).length + 2

private theorem appendWord_room (base B : ℕ) (p q : List ℤ) :
    base+((p++q).flatMap serializeInteger).length ≤ B →
    base+(p.flatMap serializeInteger).length ≤ B := by
  simp only [List.flatMap_append,List.length_append]
  omega

set_option maxHeartbeats 2000000 in
-- Every recorded word is written on the same tape before advancing the Euclidean pair.
theorem traceLoop_run (P : Program) (pc a b u L x d base w B : ℕ) (m : Memory)
    (loc : Occurs P pc traceLoopBlock) (roundSafe : TraceRoundSafe P (pc+18) L base B)
    (banks : TripleBanks a b u L) (ready : RoundReady m a b u x d)
    (order : d ≤ x) (capacity : x.size+2 ≤ L)
    (aLow : 259 ≤ a) (bLow : 259 ≤ b) (uLow : 259 ≤ u)
    (aHigh : a ≤ 259+2*L) (bHigh : b ≤ 259+2*L) (uHigh : u ≤ 259+2*L)
    (spaced : 264+5*L<base) (binary : TraceBinary base m) (bounded : BoundedMemory m B)
    (past : List ℤ) (buffer : TraceBuffer m base w past)
    (room : base+((past++traceRows x d).flatMap serializeInteger).length ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+133,out⟩ (traceLoopTicks x d) B ∧
      TraceBuffer out base w (past++traceRows x d) := by
  have place := traceLoop_placement loc
  induction d using Nat.strong_induction_on generalizing a b u x m past with
  | h d ih =>
    have bBase : 259 ≤ base := by omega
    have aLim : a+L ≤ base := by omega
    have bLim : b+L ≤ base := by omega
    have uLim : u+L ≤ base := by omega
    by_cases zero : d=0
    · subst d
      have enter : Path P ⟨pc,m⟩ ⟨pc+99,m⟩ 1 := by
        apply path1
        rw [step,place.guard]
        simp [ANTLocal.IntRAM.read,comparison,ready.divWidth,Nat.size_zero]
      have all : past++traceRows x 0 = (past++[(x:ℤ)])++[0] := by
        simp [traceRows_zero,List.append_assoc]
      have roomLast : base+((past++[(x:ℤ)]).flatMap serializeInteger).length ≤ B := by
        rw [all] at room
        exact appendWord_room _ _ _ _ room
      obtain ⟨last,lastPath,lastReady,lastBuf,lastBits⟩ :=
        traceAppend_checkpoint P (pc+99) a b u L x 0 base w B m past false place.appendLast
          banks ready order capacity bLow uLow aLim bLim uLim bBase buffer binary bounded roomLast
      have falseCase : ¬ (false=true) := by decide
      simp only [if_neg falseCase] at lastPath lastBuf
      have finalPlace : Occurs P (pc+99+17) traceAppendDiv := by
        simpa only [Nat.add_assoc,Nat.reduceAdd] using place.appendZero
      have roomZero : base+(((past++[(x:ℤ)])++[0]).flatMap serializeInteger).length ≤ B := by
        rwa [all] at room
      obtain ⟨out,outPath,_,outBuf,_⟩ :=
        traceAppend_checkpoint P (pc+99+17) a b u L x 0 base w B last
          (past++[(x:ℤ)]) true finalPlace banks lastReady order capacity bLow uLow
          aLim bLim uLim bBase lastBuf lastBits lastPath.output roomZero
      simp only [if_pos rfl] at outPath outBuf
      have both := ((BoundedPath.single enter bounded bounded).trans lastPath).trans outPath
      rw [all]
      refine ⟨out,?_,outBuf⟩
      have ticks : 1+(13+5*bitLength (x:ℤ))+(13+5*bitLength (0:ℤ)) ≤ traceLoopTicks x 0 := by
        rw [traceLoopTicks,traceWords_zero,List.length_append,traceInteger_length]
        conv_rhs => rw [euclidMachineClock,dif_pos rfl]
        simp [serializeInteger,binaryDigits,bitLength]
        omega
      simpa only [Nat.add_assoc,Nat.reduceAdd] using both.widen ticks
    · have pos := Nat.pos_of_ne_zero zero
      have next := Nat.mod_lt x pos
      have enter : Path P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 := by
        apply path1
        rw [step,place.guard]
        simp [ANTLocal.IntRAM.read,comparison,ready.divWidth,(Nat.size_pos.mpr pos).ne']
      have all : past++traceRows x d = (past++[(x:ℤ)])++traceRows d (x%d) := by
        simp [traceRows_step x d zero,List.append_assoc]
      have newRoom : base+(((past++[(x:ℤ)])++traceRows d (x%d)).flatMap serializeInteger).length ≤ B := by
        rwa [all] at room
      have roomFirst := appendWord_room _ _ _ _ newRoom
      obtain ⟨logged,loggedPath,loggedReady,loggedBuf,loggedBits⟩ :=
        traceAppend_checkpoint P (pc+1) a b u L x d base w B m past false place.appendRound
          banks ready order capacity bLow uLow aLim bLim uLim bBase buffer binary bounded roomFirst
      have falseCase : ¬ (false=true) := by decide
      simp only [if_neg falseCase] at loggedPath loggedBuf
      obtain ⟨after,divPath,afterReady,afterBanks,afterBits,frame⟩ :=
        roundSafe a b u x d logged banks loggedReady pos order capacity
          aLow bLow uLow aHigh bHigh uHigh loggedBits loggedPath.output
      have same : TraceBuffer after base w (past++[(x:ℤ)]) := by
        refine ⟨?_,?_,?_,?_,?_⟩
        · rw [frame _ (by decide) (.inl (by change 64<a;omega)),loggedBuf.count]
        · rw [frame _ (by decide) (.inl (by change 65<a;omega)),loggedBuf.cursor]
        · rw [frame _ (by decide) (.inl (by change 66<a;omega)),loggedBuf.start]
        · rw [frame _ (by decide) (.inl (by change 67<a;omega)),loggedBuf.firstWidth]
        · intro k hk
          rw [frame _ (by omega) (.inr (by omega)),loggedBuf.data k hk]
      have back : Path P ⟨pc+18+80,after⟩ ⟨pc,after⟩ 1 := by
        apply path1
        rw [step,show pc+18+80=pc+98 by omega,place.again]
        simp [ANTLocal.IntRAM.read,comparison]
      have now := (((BoundedPath.single enter bounded bounded).trans loggedPath).trans divPath).trans
        (BoundedPath.single back divPath.output divPath.output)
      have dc : d.size+2 ≤ L := by have h := Nat.size_le_size order;omega
      obtain ⟨out,afterPath,outBuf⟩ := ih (x%d) next u a b d after afterBanks afterReady next.le dc
        uLow aLow bLow uHigh aHigh bHigh afterBits divPath.output (past++[(x:ℤ)]) same newRoom
      rw [all]
      refine ⟨out,(now.trans afterPath).widen ?_,outBuf⟩
      unfold traceLoopTicks
      conv_rhs => rw [euclidMachineClock,dif_neg zero,traceWords_step x d zero,List.length_append,
        traceInteger_length,Nat.mul_add]
      omega

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

def traceInitInstructions : Program :=
  [.arithmetic .add (.direct numeratorWidth) (.constant 0) (.direct traceInitialWidth),
   .arithmetic .add (.direct traceInitialWidth) (.constant 2) (.direct traceStart),
   .arithmetic .mul (.direct traceStart) (.direct traceStart) (.direct traceStart),
   .arithmetic .mul (.direct traceStart) (.constant 1000) (.direct traceStart),
   .arithmetic .add (.direct traceStart) (.constant 259) (.direct traceStart),
   .arithmetic .add (.direct traceStart) (.constant 0) (.direct traceCursor),
   .arithmetic .add (.constant 0) (.constant 0) (.direct traceCount)]

def traceInitBlock : Block := ⟨7, fun _ => traceInitInstructions.map Instr.deterministic⟩

private theorem traceInit_fetch (P : Program) (pc : ℕ) (loc : Occurs P pc traceInitBlock)
    (j : Fin 7) : P.getD (pc+j) .halt=traceInitInstructions.getD j .halt :=
  (loc j).trans (by fin_cases j <;> rfl)

set_option maxHeartbeats 1450000 in
theorem traceInit_run (P : Program) (pc x B : ℕ) (m : Memory)
    (loc : Occurs P pc traceInitBlock) (width : m numeratorWidth=(x.size:ℤ))
    (safe : BoundedMemory m B) (room : traceStorage x≤B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+7,out⟩ 7 B ∧
      out traceCount=0 ∧ out traceStart=(traceStorage x:ℤ) ∧
      out traceCursor=(traceStorage x:ℤ) ∧ out traceInitialWidth=(x.size:ℤ) ∧
      (∀ j, j<64 ∨ 68≤j → out j=m j) := by
  let L := x.size+2
  let base := traceStorage x
  have bEq : base=259+1000*L^2 := rfl
  let u := Function.update m traceInitialWidth (x.size:ℤ)
  let v := Function.update u traceStart (L:ℤ)
  let w := Function.update v traceStart ((L^2:ℕ):ℤ)
  let q := Function.update w traceStart ((1000*L^2:ℕ):ℤ)
  let p := Function.update q traceStart (base:ℤ)
  let r := Function.update p traceCursor (base:ℤ)
  let out := Function.update r traceCount 0
  have get := traceInit_fetch P pc loc
  have f0 : P.getD pc .halt=.arithmetic .add (.direct numeratorWidth) (.constant 0) (.direct traceInitialWidth) :=
    (get ⟨0,by decide⟩).trans (by rfl)
  have f1 : P.getD (pc+1) .halt=.arithmetic .add (.direct traceInitialWidth) (.constant 2) (.direct traceStart) :=
    (get ⟨1,by decide⟩).trans (by rfl)
  have f2 : P.getD (pc+2) .halt=.arithmetic .mul (.direct traceStart) (.direct traceStart) (.direct traceStart) :=
    (get ⟨2,by decide⟩).trans (by rfl)
  have f3 : P.getD (pc+3) .halt=.arithmetic .mul (.direct traceStart) (.constant 1000) (.direct traceStart) :=
    (get ⟨3,by decide⟩).trans (by rfl)
  have f4 : P.getD (pc+4) .halt=.arithmetic .add (.direct traceStart) (.constant 259) (.direct traceStart) :=
    (get ⟨4,by decide⟩).trans (by rfl)
  have f5 : P.getD (pc+5) .halt=.arithmetic .add (.direct traceStart) (.constant 0) (.direct traceCursor) :=
    (get ⟨5,by decide⟩).trans (by rfl)
  have f6 : P.getD (pc+6) .halt=.arithmetic .add (.constant 0) (.constant 0) (.direct traceCount) :=
    (get ⟨6,by decide⟩).trans (by rfl)
  have a0 : Path P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 := by
    apply path1
    rw [step,f0]
    simp [ANTLocal.IntRAM.read,address,arithmetic,u,width]
  have a1 : Path P ⟨pc+1,u⟩ ⟨pc+2,v⟩ 1 := by
    apply path1
    rw [step,f1]
    simp [ANTLocal.IntRAM.read,address,arithmetic,v,u,L]
  have a2 : Path P ⟨pc+2,v⟩ ⟨pc+3,w⟩ 1 := by
    apply path1
    rw [step,f2]
    simp [ANTLocal.IntRAM.read,address,arithmetic,w,v,pow_two]
  have a3 : Path P ⟨pc+3,w⟩ ⟨pc+4,q⟩ 1 := by
    apply path1
    rw [step,f3]
    simp [ANTLocal.IntRAM.read,address,arithmetic,q,w,mul_comm]
  have a4 : Path P ⟨pc+4,q⟩ ⟨pc+5,p⟩ 1 := by
    apply path1
    rw [step,f4]
    simp [ANTLocal.IntRAM.read,address,arithmetic,p,q,bEq,add_comm] <;> omega
  have a5 : Path P ⟨pc+5,p⟩ ⟨pc+6,r⟩ 1 := by
    apply path1
    rw [step,f5]
    simp [ANTLocal.IntRAM.read,address,arithmetic,r,p]
  have a6 : Path P ⟨pc+6,r⟩ ⟨pc+7,out⟩ 1 := by
    apply path1
    rw [step,f6]
    simp [ANTLocal.IntRAM.read,address,arithmetic,out]
  have sq : L≤L^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by dsimp [L];omega)
  have large : L^2≤1000*L^2 := by omega
  have room' : 1000*L^2≤B := by have aux := room; change base≤B at aux; omega
  have capU : BoundedMemory u B := safe.write (by simp only [Int.natAbs_natCast]; dsimp [L] at *; omega)
  have capV : BoundedMemory v B := capU.write (by simp only [Int.natAbs_natCast]; omega)
  have capW : BoundedMemory w B := capV.write (by simp only [Int.natAbs_natCast]; omega)
  have capQ : BoundedMemory q B := capW.write (by simpa only [Int.natAbs_natCast] using room')
  have capP : BoundedMemory p B := capQ.write (by exact_mod_cast room)
  have capR : BoundedMemory r B := capP.write (by exact_mod_cast room)
  have capOut : BoundedMemory out B := capR.write (by simp)
  have s0 := (BoundedPath.single a0 safe capU).trans (BoundedPath.single a1 capU capV)
  have s1 := (s0.trans (BoundedPath.single a2 capV capW)).trans (BoundedPath.single a3 capW capQ)
  have s2 := (s1.trans (BoundedPath.single a4 capQ capP)).trans (BoundedPath.single a5 capP capR)
  refine ⟨out,s2.trans (BoundedPath.single a6 capR capOut),?_,?_,?_,?_,?_⟩
  · simp [out]
  · simp [out,r,p,base,traceStart,traceCount,traceCursor]
  · simp [out,r,base,traceCount,traceCursor]
  · simp [out,r,p,q,w,v,u,traceInitialWidth,traceStart,traceCount,traceCursor]
  · intro j hj
    simp only [out,r,p,q,w,v,u,Function.update_of_ne (show j≠traceCount by change j≠64;omega),
      Function.update_of_ne (show j≠traceCursor by change j≠65;omega),
      Function.update_of_ne (show j≠traceStart by change j≠66;omega),
      Function.update_of_ne (show j≠traceInitialWidth by change j≠67;omega)]

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision
open ANTLocal ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode Instr)
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

private theorem positiveFetched (body : Block) :
    ∀ i<9,(ScalarEuclid.relocationCode ++ deterministicCode (body.emit 9) ++
        [Instruction.halt]).getD i .halt =
      (deterministicCode ((setup false).emit 0)).getD i .halt := by
  intro i hi
  rw [List.append_assoc,euclidGetBefore _ _ _ _ (by change i<9; exact hi)]
  simp only [ScalarEuclid.relocationCode,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi]

private theorem positiveOccurrences (body : Block)
    (hlen : (deterministicCode (body.emit 9)).length=body.length) :
    Occurs (ScalarEuclid.relocationCode ++ deterministicCode (body.emit 9) ++
      [Instruction.halt]) 9 body := by
  intro i
  rw [List.append_assoc,euclidGetAfter _ _ _ _ (by change 9≤9+i.val; omega),
    show ScalarEuclid.relocationCode.length=9 by rfl,Nat.add_sub_cancel_left,
    euclidGetBefore _ _ _ _ (by rw [hlen]; exact i.isLt)]

private theorem smallBankRoom (x d : ℕ) :
    264+5*(x.size+2)≤serializedEnvelope x d := by
  let n := (serialize (EuclidInput x d)).length
  have bound : x.size≤n := by
    rw [show n=(serialize (EuclidInput x d)).length from rfl,input_width_accounting]
    have cap : x.size≤bitLength (x:ℤ) := by
      simp only [bitLength,Int.natAbs_natCast]; exact Nat.le_max_right _ _
    omega
  have step : n+1≤(n+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  change _≤1048576*(n+1)^2
  nlinarith only [bound,step]

private theorem width_le_after_gcd (x d : ℕ) (positive : 0<x) :
    bitLength (Nat.gcd x d:ℤ) ≤ bitLength (x:ℤ) := by
  simp only [bitLength,Int.natAbs_natCast]
  exact max_le_max le_rfl (Nat.size_le_size (Nat.gcd_le_left d positive))

private theorem widths_product (x d : ℕ) :
    bitLength (x:ℤ)≤bitLength x*bitLength d ∧
      bitLength (d:ℤ)≤bitLength x*bitLength d ∧ 1≤bitLength x*bitLength d := by
  have xPos : 1≤bitLength (x:ℤ) := Nat.le_max_left _ _
  have yPos : 1≤bitLength (d:ℤ) := Nat.le_max_left _ _
  have hx : bitLength (x:ℤ)≤bitLength x*bitLength d := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (bitLength x) yPos
  have hy : bitLength (d:ℤ)≤bitLength x*bitLength d := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (bitLength d) xPos
  exact ⟨hx,hy,xPos.trans hx⟩

private theorem ready_unchanged {m z : Memory} {a b u x d : ℕ}
    (h : RoundReady m a b u x d) (bLow : 259≤b) (uLow : 259≤u)
    (same : ∀ j, j<64 ∨ 68≤j → z j=m j) : RoundReady z a b u x d :=
  ⟨(same _ (Or.inl (by decide))).trans h.remPtr,
   (same _ (Or.inl (by decide))).trans h.divPtr,
   (same _ (Or.inl (by decide))).trans h.numPtr,
   (same _ (Or.inl (by decide))).trans h.numWidth,
   (same _ (Or.inl (by decide))).trans h.divWidth,
   fun j hj => (same _ (Or.inr (by omega))).trans (h.numerator j hj),
   fun j hj => (same _ (Or.inr (by omega))).trans (h.divisor j hj)⟩

set_option maxHeartbeats 2000000 in
/-- Positive-divisor execution with canonical gcd output and the complete
all-prefix store certificate. -/
theorem positiveGcd_certificate :
    PositiveEuclidCertificate false positiveEuclidProgram 900 1048576 := by
  intro x d positive order
  let P := positiveEuclidProgram
  let L := x.size+2
  let u := 259
  let b := u+L
  let a := b+L
  let B := serializedEnvelope x d
  let stop := 265+5*L
  have room : 264+5*L≤B := smallBankRoom x d
  have boot : Occurs P 9 bankBootBlock := seqLeft positiveBodyPlaced rfl
  have rest := seqRight positiveBodyPlaced rfl
  have loop : Occurs P 21 adaptiveLoopBlock := seqLeft rest rfl
  have output : Occurs P 103 canonicalGcdOutput := seqRight rest rfl
  obtain ⟨m,start,banks,ready,binary⟩ :=
    positiveBoot_bounded P x d positive order (positiveFetched positiveEuclidBody) boot
  obtain ⟨result,a',b',u',core,finished,cap,_,window⟩ :=
    StoreSafety.adaptiveLoop_store P 21 a b u L x d stop B m loop banks ready order le_rfl
      (by dsimp [a,b,u]; omega) (by dsimp [b,u]; omega) le_rfl
      (by dsimp [a,b,u]; omega) (by dsimp [b,u]; omega) (by dsimp [u]; omega)
      (by dsimp [stop]; omega) room (fun j hj _ => binary j hj) start.output
  have corePath : BoundedPath P ⟨21,m⟩ ⟨103,result⟩ (euclidMachineClock x d) B := core
  have gSize := width_le_after_gcd x d (positive.trans_le order)
  have word : u'+bitLength (Nat.gcd x d:ℤ)≤B := by
    have p := window.uHi
    have xx : bitLength (x:ℤ)=x.size := bitLength_nat_pos x (positive.trans_le order)
    dsimp [L] at room p
    omega
  obtain ⟨final,finish,correct⟩ := canonicalGcdOutput_checked P 103 u' (Nat.gcd x d)
    result output cap.numBase finished.numPtr finished.numWidth finished.numerator B corePath.output word
  obtain ⟨fuel,used,path,safe⟩ := (start.trans corePath).trans finish
  have n := input_width_accounting x d
  obtain ⟨dx,dy,prod⟩ := widths_product x d
  have cost := euclidMachineClock_le x d order
  rw [Nat.mul_assoc] at cost
  have claim : fuel≤900*bitLength x*bitLength d := by
    rw [Nat.mul_assoc]
    unfold relocationTicks at used
    omega
  refine ⟨fuel,⟨117,final⟩,claim,path,?_,correct,safe⟩
  rfl

def positiveTraceBody : Block :=
  seq bankBootBlock (seq traceInitBlock (seq traceLoopBlock traceFinishBlock))

def positiveTraceProgram : Program :=
  ScalarEuclid.relocationCode ++ deterministicCode (positiveTraceBody.emit 9) ++ [.halt]

set_option maxRecDepth 4096 in
private theorem positiveTracePlaced : Occurs positiveTraceProgram 9 positiveTraceBody :=
  positiveOccurrences positiveTraceBody (by rfl)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
/-- Positive-divisor execution recording and emitting the entire source
remainder list. The same polynomial store bound holds at all times. -/
theorem positiveTrace_certificate :
    PositiveEuclidCertificate true positiveTraceProgram 23000 1048576 := by
  intro x d positive order
  let P := positiveTraceProgram
  let L := x.size+2
  let u := 259
  let b := u+L
  let a := b+L
  let B := serializedEnvelope x d
  let base := traceStorage x
  let n := (serialize (EuclidInput x d)).length
  have xPos := positive.trans_le order
  have spaced : 264+5*L<base := traceStorage_spaced x
  have bankRoom : 264+5*L≤B := smallBankRoom x d
  have inputLen : n=bitLength x+bitLength d+5 := input_width_accounting x d
  have stageRoom : base+(traceWords x d).length+1≤B := by
    have aux : base+(traceWords x d).length+1≤4096*(n+1)^2 :=
      traceStorage_room x d (n+1) order (by omega)
    exact aux.trans (Nat.mul_le_mul_right _ (by decide : 4096≤1048576))
  have boot : Occurs P 9 bankBootBlock := seqLeft positiveTracePlaced rfl
  have t0 := seqRight positiveTracePlaced rfl
  have init : Occurs P 21 traceInitBlock := seqLeft t0 rfl
  have t1 := seqRight t0 rfl
  have loop : Occurs P 28 traceLoopBlock := seqLeft t1 rfl
  have finish : Occurs P 161 traceFinishBlock := seqRight t1 rfl
  have loc := traceLoop_placement loop
  obtain ⟨m,first,banks,ready,bit⟩ :=
    positiveBoot_bounded P x d positive order (positiveFetched positiveTraceBody) boot
  obtain ⟨v,seed,count,atBase,cursor,width,frame⟩ :=
    traceInit_run P 21 x B m init ready.numWidth first.output (by omega)
  have loaded : RoundReady v a b u x d := ready_unchanged ready (by dsimp [b,u]; omega)
    (by dsimp [u]; omega) frame
  have empty : TraceBuffer v base x.size [] :=
    ⟨count,by simpa using cursor,atBase,width,fun i h => by simp at h⟩
  have allDigits : TraceBinary base v := by
    intro j hj high
    rw [frame j (Or.inr (by omega))]
    exact bit j hj
  have kernel : TraceRoundSafe P (28+18) L base B := by
    intro aa bb uu xx dd mm bs rd pp oo capacity alo blo ulo ahi bhi uhi hb hm
    obtain ⟨out,cycle,result,geo,bits,keep⟩ :=
      StoreSafety.adaptiveRound_store P (28+18) aa bb uu L xx dd base B mm loc.divide
        bs rd pp oo capacity alo blo ulo ahi bhi uhi spaced bankRoom hb hm
    have check : BoundedPath P ⟨28+18,mm⟩ ⟨28+18+80,out⟩
        (20+13*(dd.size+1)+(xx.size-dd.size+1)*(20+32*(dd.size+1))) B := cycle
    exact ⟨out,check.widen (by dsimp [actualRoundClock]; omega),result,geo,bits,keep⟩
  have prepareRoom : base+(([]++traceRows x d).flatMap serializeInteger).length≤B := by
    change base+(traceWords x d).length≤B
    omega
  obtain ⟨s,rounds,buffer⟩ := traceLoop_run P 28 a b u L x d base x.size B v loop kernel
    banks loaded order le_rfl (by dsimp [a,b,u]; omega) (by dsimp [b,u]; omega)
    (by dsimp [u]; omega) (by dsimp [a,b,u]; omega) (by dsimp [b,u]; omega)
    (by dsimp [u]; omega) spaced allDigits seed.output [] empty prepareRoom
  have buffer : TraceBuffer s base x.size (traceRows x d) := by simpa using buffer
  let body := (traceWords x d).drop 2
  have length : (traceWords x d).length=2+body.length := traceWords_drop_length x d xPos
  have starts : s traceCursor=((base+2+body.length:ℕ):ℤ) := by
    have h := buffer.cursor
    change s traceCursor = ((base+(traceWords x d).length:ℕ):ℤ) at h
    rw [length] at h
    simpa only [Nat.add_assoc] using h
  have contents : ∀ j<body.length, s (base+2+j)=body.getD j 0 := by
    intro j hj
    have got := buffer.data (2+j) (by change 2+j<(traceWords x d).length; omega)
    rw [← Nat.add_assoc] at got
    change s (base+2+j)=(traceWords x d).getD (2+j) 0 at got
    rw [got]
    simp [body,List.getD_eq_getElem?_getD,List.getElem?_drop]
  obtain ⟨out,drain,writes⟩ :=
    traceFinish_run P 161 base (traceRows x d).length x.size B body s finish
      (by omega) buffer.start buffer.count buffer.firstWidth starts contents rounds.output (by omega)
  have correct : outputMatches out (traceRows x d) := by
    intro j hj
    rw [traceWords_header x d xPos] at hj ⊢
    have inside : j<body.length+3 := by simpa [body,Nat.add_assoc] using hj
    exact writes j (by omega)
  obtain ⟨fuel,used,executed,safety⟩ := ((first.trans seed).trans rounds).trans drain
  have timeTrace := traceLoop_present_ticks_le x d order
  rw [Nat.mul_assoc] at timeTrace
  obtain ⟨dx,dy,prod⟩ := widths_product x d
  have exactCost : fuel≤23000*bitLength x*bitLength d := by
    rw [Nat.mul_assoc]
    unfold traceLoopTicks relocationTicks at used
    change _ ≤ (((4+(5*(n-2)+1)+12)+7)+
      (euclidMachineClock x d+15*(traceWords x d).length+2))+(12+5*body.length) at used
    omega
  refine ⟨fuel,⟨177,out⟩,exactCost,executed,?_,correct,safety⟩
  rfl

end ANT.Ch4.AdaptiveDivision
end

@[expose] public section
namespace ANT.Ch4

open ANTLocal ANTLocal.IntRAM AdaptiveDivision

/-- Actual bit-RAM construction of the full Euclidean remainder trace. -/
theorem euclid_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ a b : ℕ, b ≤ a →
        ComputesWithin program [(a : ℤ), (b : ℤ)]
          ((Euclid.trace a b).map (fun row ↦ (row.r : ℤ)))
          (K * (bitLength a : ℝ) * (bitLength b : ℝ)) C d := by
  refine ⟨guardedEuclid true positiveTraceProgram, ((23000+6:ℕ):ℝ), by norm_num,
    1048576, 2, by decide, ?_⟩
  exact universal_guarded_euclid true positiveTraceProgram 23000 1048576 (by decide)
    positiveTrace_certificate

/-- Actual bit-RAM construction of the final canonical gcd. -/
theorem euclid_gcd_actual_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ a b : ℕ, b ≤ a →
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(Nat.gcd a b : ℤ)]
          (K * (bitLength a : ℝ) * (bitLength b : ℝ)) C d := by
  refine ⟨guardedEuclid false positiveEuclidProgram, ((900+6:ℕ):ℝ), by norm_num,
    1048576, 2, by decide, ?_⟩
  exact universal_guarded_euclid false positiveEuclidProgram 900 1048576 (by decide)
    positiveGcd_certificate

end ANT.Ch4
end

#check @ANT.Ch4.euclid_running_time
#check @ANT.Ch4.euclid_gcd_actual_running_time

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.IntRAM

/-- A section of the certified restoring tape. Instructions outside the
section stop execution, so a certified path cannot cross an inserted block. -/
def roundSection (lo hi : ℕ) : Program :=
  (List.range 80).map fun i =>
    if lo ≤ i ∧ i < hi then roundTape.getD i .halt else .halt

theorem section_fetch (lo hi i : ℕ) (h : i < 80) :
    (roundSection lo hi).getD i .halt =
      if lo ≤ i ∧ i < hi then roundTape.getD i .halt else .halt := by
  have ok : i < (List.range 80).length := by simpa using h
  simp [roundSection,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ok]

private theorem section_live {lo hi : ℕ} {s t : State}
    (h : step (roundSection lo hi) s = some t) :
    s.pc < 80 ∧ lo ≤ s.pc ∧ s.pc < hi := by
  have live : (roundSection lo hi).getD s.pc .halt ≠ .halt := by
    intro stop
    unfold step at h
    rw [stop] at h
    cases h
  have width : s.pc < 80 := by
    by_contra! large
    have beyond : (roundSection lo hi).length ≤ s.pc := by simpa [roundSection] using large
    apply live
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none beyond]
    rfl
  rw [section_fetch _ _ _ width] at live
  by_cases inside : lo ≤ s.pc ∧ s.pc < hi
  · exact ⟨width,inside⟩
  · simp [inside] at live

private theorem section_step {P : Program} {base lo hi : ℕ} {s t : State}
    (contents : ∀ i < 80, lo ≤ i → i < hi →
      P.getD (base+i) .halt = shiftInstruction base (roundTape.getD i .halt))
    (execution : step (roundSection lo hi) s = some t) :
    step P (shiftState base s) = some (shiftState base t) := by
  obtain ⟨live,low,high⟩ := section_live execution
  have code := contents s.pc live low high
  have old := section_fetch lo hi s.pc live
  rw [if_pos ⟨low,high⟩] at old
  unfold step at execution ⊢
  simp only [shiftState] at code ⊢
  rw [old] at execution
  rw [code]
  cases instr : roundTape.getD s.pc .halt with
  | halt => rw [instr] at execution; contradiction
  | arithmetic o a b dest =>
    rw [instr] at execution
    cases l : ANTLocal.IntRAM.read s.memory a with
    | none => simp [l] at execution
    | some x =>
      cases r : ANTLocal.IntRAM.read s.memory b with
      | none => simp [l,r] at execution
      | some y =>
        cases v : arithmetic o x y with
        | none => simp [l,r,v] at execution
        | some z =>
          cases d : address s.memory dest with
          | none => simp [l,r,v,d] at execution
          | some k =>
            simp [l,r,v,d] at execution
            subst t
            simp [shiftInstruction,l,r,v,d,Nat.add_assoc]
  | branch o a b target =>
    rw [instr] at execution
    cases l : ANTLocal.IntRAM.read s.memory a with
    | none => simp [l] at execution
    | some x =>
      cases r : ANTLocal.IntRAM.read s.memory b with
      | none => simp [l,r] at execution
      | some y =>
        cases taken : comparison o x y <;> simp [l,r,taken] at execution <;> subst t
        all_goals simp [shiftInstruction,l,r,taken,Nat.add_assoc]

/-- Relocate one of the existing bounded tape sections into a larger program
without imposing any condition on the instructions outside the section. -/
theorem section_bounded {P : Program} {base lo hi L stop B e : ℕ} {s t : State}
    (contents : ∀ i < 80, lo ≤ i → i < hi →
      P.getD (base+i) .halt = shiftInstruction base (roundTape.getD i .halt))
    (sep : 264+5*L < stop) (cap : 264+5*L ≤ B)
    (start : Good L stop B (roundTag s.pc) s.memory)
    (execution : run (roundSection lo hi) s e = some t) :
    run P (shiftState base s) e = some (shiftState base t) ∧
      Good L stop B (roundTag t.pc) t.memory := by
  induction e generalizing t with
  | zero =>
    change some s = some t at execution
    cases execution
    exact ⟨rfl,start⟩
  | succ e ih =>
    rw [run] at execution ⊢
    cases prior : run (roundSection lo hi) s e with
    | none => simp [prior] at execution
    | some mid =>
      rw [prior,Option.bind_some] at execution
      obtain ⟨replay,good⟩ := ih prior
      rw [replay,Option.bind_some]
      refine ⟨section_step contents execution,step_safe sep cap good ?_ execution⟩
      obtain ⟨live,inside⟩ := section_live execution
      rw [section_fetch _ _ _ live, if_pos inside]
      exact roundAccepted _ live

theorem section_bounded_path {P : Program} {base lo hi L stop B j : ℕ} {s t : State}
    (contents : ∀ i < 80, lo ≤ i → i < hi →
      P.getD (base+i) .halt = shiftInstruction base (roundTape.getD i .halt))
    (sep : 264+5*L < stop) (cap : 264+5*L ≤ B)
    (start : Good L stop B (roundTag s.pc) s.memory)
    (path : ∃ e ≤ j, run (roundSection lo hi) s e = some t) :
    BoundedPath P (shiftState base s) (shiftState base t) j B ∧
      Good L stop B (roundTag t.pc) t.memory := by
  obtain ⟨e,cost,h⟩ := path
  obtain ⟨arrived,last⟩ := section_bounded contents sep cap start h
  refine ⟨⟨e,cost,arrived,?_⟩,last⟩
  intro elapsed range v hv
  have split : e = elapsed + (e-elapsed) := by omega
  rw [split,splitRun] at h
  cases prior : run (roundSection lo hi) s elapsed with
  | none => simp [prior] at h
  | some mid =>
    obtain ⟨reach,safe⟩ := section_bounded contents sep cap start prior
    have same := Option.some.inj (hv.symm.trans reach)
    rw [same]
    exact safe.bound

/-- Named entry to the certified low-register and binary heap invariant. -/
abbrev RoundGood (L stop B pc : ℕ) (m : Memory) : Prop :=
  Good L stop B (roundTag pc) m

/-- Banks supplied by the relocation and setup blocks are suitable for the
first instruction of the certified Euclidean round. -/
theorem roundGood_start {L stop B a b u x d : ℕ} {m : Memory}
    (ready : RoundReady m a b u x d) (window : BankWindow a b u L)
    (order : d ≤ x) (capacity : x.size+2 ≤ L)
    (binary : BinaryHeap stop m) (bound : StoreBound B m) :
    RoundGood L stop B 0 m := by
  refine ⟨?_,?_,binary,bound⟩
  · intro i box present
    by_cases small : i < 64
    · interval_cases i <;> simp [roundTag,roundSlots,boundedSlot] at present
      all_goals subst box
      all_goals simp only [Inside,Aff.at,zero_mul,add_zero,zero_add]
      · rw [ready.remPtr]; have := window.aLo; have := window.aHi; omega
      · rw [ready.divPtr]; have := window.bLo; have := window.bHi; omega
      · rw [ready.numPtr]; have := window.uLo; have := window.uHi; omega
      · rw [ready.numWidth]; omega
      · rw [ready.divWidth]; have := Nat.size_le_size order; omega
    · simp [boundedSlot,small] at present
  · intro _
    rw [← show numeratorWidth = 40 by rfl,← show divisorWidth = 41 by rfl,
      ready.divWidth,ready.numWidth]
    exact_mod_cast Nat.size_le_size order

/-- If the added computation restores the original low registers and
continues to hold a binary heap, the original next-instruction invariant
survives the insertion. -/
theorem roundGood_frame {L stop B pc : ℕ} {m n : Memory}
    (h : RoundGood L stop B pc m) (same : ∀ r < 64, n r = m r)
    (binary : BinaryHeap stop n) (bound : StoreBound B n) :
    RoundGood L stop B pc n := by
  refine ⟨?_,?_,binary,bound⟩
  · intro r box needed
    have small : r < 64 := by
      by_contra bad
      simp [boundedSlot,bad] at needed
    rw [same r small]
    exact h.slots r box needed
  · intro relevant
    rw [same 41 (by decide),same 40 (by decide)]
    exact h.ordered relevant

private theorem rewind_cert : checkBranch (roundTag 62) (roundTag 13) .eq
    (.constant 0) (.constant 0) true = true := by decide

/-- The injected instructions replace the unconditional column rewind.
Re-establish the previous comparison's values and use its checked jump
certificate to return to the earlier scan test. -/
theorem roundGood_rewind {L stop B : ℕ} {m : Memory}
    (h : RoundGood L stop B 62 m) : RoundGood L stop B 13 m :=
  branch_sound h .eq (rfl : ANTLocal.IntRAM.read m (.constant 0) = some 0)
    (rfl : ANTLocal.IntRAM.read m (.constant 0) = some 0) rewind_cert

end ANT.Ch4.AdaptiveDivision.StoreSafety
end

@[expose] public section
namespace ANT.Ch4.AdaptiveDivision
open ANTLocal ANTLocal.IntRAM
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication

/-- Execute the existing width setup and high-remainder seed, stopping before
the caller's variant of the restoring scan. -/
theorem adaptiveRound_prepare (P : Program) (pc a b u L x d : ℕ) (m : Memory)
    (setup : Occurs P pc widthSetupBlock)
    (seed : Occurs P (pc + 3) seedBlock)
    (banks : TripleBanks a b u L)
    (ready : RoundReady m a b u x d) (positive : 0 < d) (order : d ≤ x)
    (capacity : x.size + 2 ≤ L) :
    let t := x.size - d.size + 1
    let w := d.size + 1
    ∃ out, Path P ⟨pc,m⟩ ⟨pc + 13,out⟩ (7 + 7*w) ∧
      ScanReady out a b u w t x d t ∧ ScanBanks a b u w t ∧
      x / 2^t < d ∧ 2*(d:ℤ) ≤ 2^w ∧
      (∀ k, 32 ≤ k → k ≠ scanWidth → k ≠ scanCursor → k ≠ scanSeed →
        (k < a ∨ a+w ≤ k) → out k=m k) := by
  let t := x.size-d.size+1
  let w := d.size+1
  have sizeOrder : d.size ≤ x.size := Nat.size_le_size order
  have extent : t+w=x.size+2 := by dsimp [t,w]; omega
  have capW : w ≤ L := by dsimp [w]; omega
  have aBig := banks.remBase
  have bBig := banks.divBase
  have uBig := banks.numBase
  have fullBanks : ScanBanks a b u w (t+w) := by
    refine ⟨aBig,bBig,uBig,?_,?_⟩
    · rcases banks.remDiv with left|right
      · exact .inl (by omega)
      · exact .inr (by omega)
    · rcases banks.remNum with left|right
      · exact .inl (by omega)
      · exact .inr (by omega)
  have lowBanks : ScanBanks a b u w t := by
    refine ⟨aBig,bBig,uBig,fullBanks.apartDiv,?_⟩
    exact Or.imp id (by intro h; omega) fullBanks.apartNum
  obtain ⟨mid,setupPath,midW,midT,setupFrame⟩ :=
    widthSetup_run P pc x d m setup order ready.numWidth ready.divWidth
  have keep (k : ℕ) (h : 64 ≤ k) : mid k=m k :=
    setupFrame k (by change k ≠ 35; omega) (by change k ≠ 37; omega)
  have digitsN (i : ℕ) (hi : i < t+w) : mid (u+i)=(((x/2^i)%2:ℕ):ℤ) := by
    exact (keep _ (by omega)).trans (ready.numerator i (by omega))
  have digitsD (i : ℕ) (hi : i < w) : mid (b+i)=(((d/2^i)%2:ℕ):ℤ) := by
    exact (keep _ (by omega)).trans (ready.divisor i (by dsimp [w] at hi; omega))
  have divBins (i : ℕ) (hi : i < w) : mid (b+i)=0 ∨ mid (b+i)=1 := by
    rw [digitsD i hi]
    have lt : (d/2^i)%2 < 2 := Nat.mod_lt _ (by decide)
    have cases : (d/2^i)%2=0 ∨ (d/2^i)%2=1 := by omega
    rcases cases with zero|one
    · exact .inl (congrArg (fun z : ℕ ↦ (z:ℤ)) zero)
    · exact .inr (congrArg (fun z : ℕ ↦ (z:ℤ)) one)
  have divValue : wordValue mid b w=(d:ℤ) := by
    have small : d < 2^w := (Nat.lt_size_self d).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
    rw [highPrefix_value mid d b 0 w (fun i hi => by simpa using digitsD i hi),
      pow_zero,Nat.div_one,Nat.mod_eq_of_lt small]
  have initial : SeedReady mid a b u w t x d :=
    ⟨(setupFrame _ (by decide) (by decide)).trans ready.remPtr,
     (setupFrame _ (by decide) (by decide)).trans ready.divPtr,
     (setupFrame _ (by decide) (by decide)).trans ready.numPtr,
     midW,midT,divBins,divValue,digitsN⟩
  have width_eq (n : ℕ) (pos : 0 < n) : bitLength (n:ℤ)=n.size := by
    unfold bitLength
    rw [Int.natAbs_natCast]
    exact max_eq_right (Nat.size_pos.mpr pos)
  have reduced : x / 2^t < d := by
    simpa only [t,width_eq x (positive.trans_le order),width_eq d positive] using
      (euclidean_division_column_width x d positive order).1
  have fits : 2*(d:ℤ) ≤ 2^w := by
    simpa only [w,width_eq d positive] using divisor_fits_column d
  obtain ⟨out,seedPath,scanned,seedFrame⟩ :=
    seedBlock_run P (pc+3) a b u w t x d mid seed fullBanks initial reduced fits
  refine ⟨out,?_,scanned,lowBanks,reduced,fits,?_⟩
  · have complete := path_trans setupPath seedPath
    exact bound_mono (by simpa only [Nat.add_assoc] using complete) (by omega)
  · intro k high ow oc os away
    exact (seedFrame k high os away).trans (setupFrame k ow oc)

/-- Finish a restoring scan that already reached zero remaining columns.
The same trim, padding, and rotation work for any linked quotient bookkeeping. -/
theorem adaptiveRound_finish (P : Program) (pc a b u L x d : ℕ) (m : Memory)
    (trim : Occurs P pc trimBlock)
    (pad : Occurs P (pc+7) padRemainderBlock)
    (rotate : Occurs P (pc+11) rotateBanksBlock)
    (banks : TripleBanks a b u L)
    (positive : 0 < d) (order : d ≤ x) (capacity : x.size+2 ≤ L)
    (ready : ScanReady m a b u (d.size+1) (x.size-d.size+1) x d 0)
    (divWidth : m divisorWidth=(d.size:ℤ)) (divBits : PaddedBits m b d) :
    ∃ out, Path P ⟨pc,m⟩ ⟨pc+17,out⟩ (12+6*(d.size+1)) ∧
      RoundReady out u a b d (x%d) ∧ TripleBanks u a b L ∧
      (∀ k, k ≠ ptr → (k<32 ∨ 42<k) →
        (k<a ∨ a+L≤k) → out k=m k) := by
  let w := d.size+1
  let z := x%d
  have range : z.size ≤ d.size := Nat.size_le_size (Nat.mod_lt x positive).le
  have sizeOrder : d.size ≤ x.size := Nat.size_le_size order
  have capZ : z.size+2 ≤ L := by omega
  have aBig := banks.remBase
  have bBig := banks.divBase
  have uBig := banks.numBase
  have rValue : wordValue m a w=(z:ℤ) := by simpa only [pow_zero,Nat.div_one] using ready.remValue
  obtain ⟨s,trimmed,trimWidth,tFrame⟩ :=
    trimBlock_run P pc a w z m trim aBig ready.remPtr ready.activeWidth rValue ready.remBinary
  have sBase : s scanRemainder=(a:ℤ) := (tFrame _ (by decide) (by decide)).trans ready.remPtr
  obtain ⟨p,padded,pad0,pad1,pFrame⟩ := padRemainder_run P (pc+7) a z.size s pad aBig sBase trimWidth
  obtain ⟨out,rotated,nextU,nextB,nextA,nextX,nextD,rotFrame⟩ := rotateBanks_run P (pc+11) p rotate
  have fixed (k : ℕ) (scratch : k ≠ ptr) (ctrl : k<32 ∨ 42<k) :
      out k=p k := by
    exact rotFrame k (by change k ≠ 42; omega) (by change k ≠ 34; omega)
      (by change k ≠ 33; omega) (by change k ≠ 32; omega)
      (by change k ≠ 40; omega) (by change k ≠ 41; omega)
  have highFrame (k : ℕ) (np : k ≠ ptr) (ctrl : k<32 ∨ 42<k)
      (away : k<a ∨ a+L≤k) : out k=m k := by
    exact (fixed k np ctrl).trans ((pFrame k np (by omega) (by omega)).trans
      (tFrame k np (by change k ≠ 39; omega)))
  have pReg (k : ℕ) (hk : k<64) (np : k ≠ ptr) (nt : k ≠ trimmedWidth) : p k=m k :=
    (pFrame k np (by omega) (by omega)).trans (tFrame k np nt)
  have newBits : PaddedBits out a z := by
    intro i hi
    rw [fixed _ (by change a+i ≠ 19; omega) (.inr (by omega))]
    by_cases small : i<z.size
    · have payload := wordValue_digits m a w z ready.remBinary rValue i (by dsimp [w]; omega)
      exact (pFrame _ (by change a+i ≠ 19; omega) (by omega) (by omega)).trans
        ((tFrame _ (by change a+i ≠ 19; omega) (by change a+i ≠ 39; omega)).trans payload)
    · have zSmall : z < 2^i := (Nat.lt_size_self z).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [Nat.div_eq_of_lt zSmall,Nat.zero_mod,Nat.cast_zero]
      by_cases atFirst : i=z.size
      · simpa only [atFirst] using pad0
      · have atSecond : i=z.size+1 := by omega
        simpa only [atSecond,Nat.add_assoc] using pad1
  have oldBits : PaddedBits out b d := by
    intro i hi
    have outside : b+i<a ∨ a+L≤b+i := by
      rcases banks.remDiv with first|last
      · exact .inr (by omega)
      · exact .inl (by omega)
    exact (highFrame _ (by change b+i ≠ 19; omega) (.inr (by omega)) outside).trans (divBits i hi)
  have nextWidth : p trimmedWidth=(z.size:ℤ) :=
    (pFrame _ (by decide) (by change 39 ≠ a+z.size; omega)
      (by change 39 ≠ a+z.size+1; omega)).trans trimWidth
  refine ⟨out,?_,⟨?_,?_,?_,?_,nextD.trans nextWidth,oldBits,newBits⟩,
    ⟨uBig,aBig,bBig,banks.remNum.symm,banks.divNum.symm,banks.remDiv⟩,highFrame⟩
  · have pJoin : Path P ⟨pc,m⟩ ⟨pc+11,p⟩ ((2+6*w)+4) := by
      simpa only [Nat.add_assoc] using path_trans trimmed padded
    have complete : Path P ⟨pc,m⟩ ⟨pc+17,out⟩ (((2+6*w)+4)+6) := by
      simpa only [Nat.add_assoc] using path_trans pJoin rotated
    exact bound_mono complete (by dsimp [w]; omega)
  · exact nextA.trans ((pReg _ (by decide) (by decide) (by decide)).trans ready.numPtr)
  · exact nextB.trans ((pReg _ (by decide) (by decide) (by decide)).trans ready.remPtr)
  · exact nextU.trans ((pReg _ (by decide) (by decide) (by decide)).trans ready.divPtr)
  · exact nextX.trans ((pReg _ (by decide) (by decide) (by decide)).trans divWidth)

end ANT.Ch4.AdaptiveDivision
end
