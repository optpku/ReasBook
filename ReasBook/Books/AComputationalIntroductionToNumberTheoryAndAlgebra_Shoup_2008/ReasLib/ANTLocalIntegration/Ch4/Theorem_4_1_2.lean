/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Theorem 4 1 2: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

/-- Sum the size of the current divisor times the size of its quotient. -/
def euclidDivisionWork (a b : ℕ) : ℕ :=
  ((List.range (Euclid.divisions a b)).map fun j ↦
    bitLength (Euclid.r a b (j + 1)) * bitLength (Euclid.q a b (j + 1))).sum

theorem euclidDivisionWork_le (a b : ℕ) (hab : b ≤ a) :
    euclidDivisionWork a b ≤ 3 * bitLength a * bitLength b := by
      let L (n : ℕ) := bitLength (n : ℤ)
      have hsize (n : ℕ) (hn : 0 < n) : L n = n.size := by
        simp only [L, bitLength, Int.natAbs_natCast]
        exact max_eq_right (Nat.size_pos.mpr hn)
      have hmono (n m : ℕ) (hle : n ≤ m) : L n ≤ L m := by
        simp only [L, bitLength, Int.natAbs_natCast]
        exact max_le_max le_rfl (Nat.size_le_size hle)
      have hzero (A : ℕ) : euclidDivisionWork A 0 = 0 := by
        simp [euclidDivisionWork, Euclid.divisions, Euclid.trace]
      have htraceLen : ∀ B A : ℕ, 2 ≤ (Euclid.trace A B).length := by
        intro B
        induction B using Nat.strong_induction_on with
        | h B ih =>
          intro A
          by_cases hb : B = 0
          · subst B
            simp [Euclid.trace]
          · have h := ih (A % B) (Nat.mod_lt A (Nat.pos_of_ne_zero hb)) B
            rw [Euclid.trace]
            simp only [hb, reduceDIte, List.length_cons, List.length_map]
            omega
      have hwork (A B : ℕ) (hb : B ≠ 0) :
          euclidDivisionWork A B = L B * L (A / B) + euclidDivisionWork B (A % B) := by
        let f : Euclid.Row → Euclid.Row :=
          fun row ↦ ⟨row.r, row.t, row.s - (A / B : ℕ) * row.t⟩
        have htr : Euclid.trace A B = ⟨A, 1, 0⟩ :: (Euclid.trace B (A % B)).map f := by
          rw [Euclid.trace]
          simp only [hb, reduceDIte, f]
        have hdiv : Euclid.divisions A B = Euclid.divisions B (A % B) + 1 := by
          have hl := htraceLen (A % B) B
          unfold Euclid.divisions
          rw [htr, List.length_cons, List.length_map]
          omega
        have hfirst (X Y : ℕ) : Euclid.r X Y 0 = X := by
          change ((Euclid.trace X Y).getD 0 ⟨0, 0, 0⟩).r = X
          rw [Euclid.trace]
          split <;> rfl
        have hshift (j : ℕ) : Euclid.r A B (j + 1) = Euclid.r B (A % B) j := by
          change ((Euclid.trace A B).getD (j + 1) ⟨0, 0, 0⟩).r = _
          rw [htr]
          change (((Euclid.trace B (A % B)).map f).getD j ⟨0, 0, 0⟩).r = _
          have hm (xs : List Euclid.Row) (i : ℕ) :
              ((xs.map f).getD i ⟨0, 0, 0⟩).r = (xs.getD i ⟨0, 0, 0⟩).r := by
            induction xs generalizing i with
            | nil => rfl
            | cons x xs ih =>
              cases i with
              | zero => rfl
              | succ i => exact ih i
          exact hm _ _
        have hb1 : Euclid.r A B 1 = B := (hshift 0).trans (hfirst _ _)
        have hq1 : Euclid.q A B 1 = A / B := by
          unfold Euclid.q
          simp [hfirst, hb1]
        have hq (j : ℕ) : Euclid.q A B (j + 2) = Euclid.q B (A % B) (j + 1) := by
          unfold Euclid.q
          simp only [if_neg (show j + 2 ≠ 0 by omega), if_neg (show j + 1 ≠ 0 by omega)]
          rw [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
          rw [hshift j, hshift (j + 1)]
        unfold euclidDivisionWork
        rw [hdiv, List.range_succ_eq_map, List.map_cons, List.sum_cons, hb1, hq1, List.map_map]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        rw [hshift (j + 1), hq j]
      have hpow (n : ℕ) (hn : 0 < n) : 2 ^ (n.size - 1) ≤ n := by
        apply Nat.lt_size.mp
        have hs := Nat.size_pos.mpr hn
        omega
      have hquot (A B : ℕ) (hb : 0 < B) (hab : B ≤ A) : L (A / B) + L B ≤ L A + 1 := by
        have ha := lt_of_lt_of_le hb hab
        have hq := Nat.div_pos hab hb
        have hprod : 2 ^ (B.size - 1 + ((A / B).size - 1)) ≤ A := by
          rw [pow_add]
          exact (Nat.mul_le_mul (hpow B hb) (hpow (A / B) hq)).trans (Nat.mul_div_le _ _)
        have hlt := Nat.lt_size.mpr hprod
        have hsB := Nat.size_pos.mpr hb
        have hsq := Nat.size_pos.mpr hq
        rw [hsize _ hq, hsize _ hb, hsize _ ha]
        omega
      have hrsize (A B : ℕ) (hb : 0 < B) (hab : B ≤ A) (hr : 0 < A % B) :
          L (A % B) + 1 ≤ L A := by
        have hlt := Nat.mod_lt A hb
        have hq := Nat.div_pos hab hb
        have hm := Nat.le_mul_of_pos_right B hq
        have ht := Nat.mod_add_div A B
        have hhalf : 2 * (A % B) < A := by omega
        have hs := Nat.size_pos.mpr hr
        have hp : 2 ^ (A % B).size ≤ A := by
          calc
            _ = 2 ^ ((A % B).size - 1 + 1) := congrArg (fun k : ℕ => (2 : ℕ) ^ k) (by omega)
            _ = 2 * 2 ^ ((A % B).size - 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 * (A % B) := Nat.mul_le_mul_left _ (hpow _ hr)
            _ ≤ A := hhalf.le
        rw [hsize _ hr, hsize _ (lt_of_lt_of_le hb hab)]
        exact Nat.lt_size.mpr hp
      have hmain : ∀ B A : ℕ, B ≤ A → euclidDivisionWork A B ≤ L B * (2 * L A + L B) := by
        intro B
        induction B using Nat.strong_induction_on with
        | h B ih =>
          intro A hBA
          by_cases hb : B = 0
          · rw [hb, hzero]
            exact Nat.zero_le _
          · have hbpos := Nat.pos_of_ne_zero hb
            rw [hwork A B hb]
            by_cases hr : A % B = 0
            · rw [hr, hzero, add_zero]
              apply Nat.mul_le_mul_left
              have hle := hmono (A / B) A (Nat.div_le_self ..)
              omega
            · have hlt := Nat.mod_lt A hbpos
              have hi := ih (A % B) hlt B hlt.le
              have hrem := hrsize A B hbpos hBA (Nat.pos_of_ne_zero hr)
              have hq := hquot A B hbpos hBA
              calc
                _ ≤ L B * L (A / B) + L B * (2 * L B + L (A % B)) :=
                  Nat.add_le_add_left (hi.trans (Nat.mul_le_mul_right _
                    (hmono _ _ hlt.le))) _
                _ = L B * (L (A / B) + (2 * L B + L (A % B))) := (Nat.mul_add ..).symm
                _ ≤ L B * (2 * L A + L B) := Nat.mul_le_mul_left _ (by omega)
      calc
        _ ≤ L b * (2 * L a + L b) := hmain b a hab
        _ ≤ L b * (3 * L a) := Nat.mul_le_mul_left _ (by
          have h := hmono b a hab
          omega)
        _ = _ := by rw [Nat.mul_comm]

/-- For a zero divisor the gcd computation retains the first encoded integer and changes
the list header from two outputs to one. -/
def euclidZeroGcdProgram : Program :=
  [.arithmetic .add (.constant 1) (.constant 0) (.direct 0), .halt]

theorem euclidZeroGcdProgram_computes (a : ℕ) :
    ComputesWithin euclidZeroGcdProgram [(a : ℤ), 0] [(Nat.gcd a 0 : ℕ)] 2 1 1 := by
  rw [Nat.gcd_zero_right]
  let input : List ℤ := [(a : ℤ), 0]
  let m := inputMemory input
  let m' := Function.update m 0 1
  let final : State := ⟨1, m'⟩
  have hIn : serialize input = (2 : ℤ) :: (serializeInteger a ++ serializeInteger 0) := by
    simp [input, serialize]
  have hOut : serialize [(a : ℤ)] = (1 : ℤ) :: serializeInteger a := by
    simp [serialize]
  have hrun : run euclidZeroGcdProgram ⟨0, m⟩ 1 = some final := by
    rfl
  refine ⟨2, by norm_num, 1, final, rfl, hrun, rfl, ?_, ?_⟩
  · intro i hi
    change m' i = (serialize [(a : ℤ)]).getD i 0
    rw [hOut] at hi ⊢
    cases i with
    | zero => simp [m']
    | succ i =>
      have hlt : i < (serializeInteger a).length := by
        simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      simp [m', m, inputMemory, hIn, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt]
  · have hBound : ∀ i : ℕ, (m i).natAbs ≤ (serialize input).length + 1 := by
      let ds := binaryDigits a
      have hser : serialize input = ([2, 0, (ds.length : ℤ)] ++ ds.map Int.ofNat) ++ [0, 1, 0] := by
        rw [hIn]
        simp [serializeInteger, ds, binaryDigits, Nat.cast_nonneg]
      have hlength : (serialize input).length = ds.length + 6 := by
        rw [hser]
        simp
      have hb : ∀ z ∈ serialize input, Int.natAbs z ≤ (serialize input).length + 1 := by
        intro z hz
        rw [hlength]
        rw [hser, List.mem_append, List.mem_append] at hz
        rcases hz with (h | h) | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;> norm_num <;> omega
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
          have hdb : d < 2 := by
            by_cases h0 : a = 0
            · simp [ds, binaryDigits, h0] at hd
              omega
            · exact Nat.digits_lt_base (by decide) (by simpa [ds, binaryDigits, h0] using hd)
          change d ≤ ds.length + 6 + 1
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;> norm_num <;> omega
      intro i
      change ((serialize input).getD i 0).natAbs ≤ _
      by_cases h : i < (serialize input).length
      · rw [← List.getElem_eq_getD (h := h)]
        exact hb _ (List.getElem_mem h)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    intro elapsed helapsed state hs i
    by_cases hzero : elapsed = 0
    · subst elapsed
      simp only [run, Option.some.injEq] at hs
      subst state
      simpa using hBound i
    · have hone : elapsed = 1 := by omega
      subst elapsed
      rw [hrun, Option.some.injEq] at hs
      subst state
      change (m' i).natAbs ≤ 1 * ((serialize input).length + 1 + 1)^1
      by_cases hi : i = 0
      · subst i
        simp [m']
      · simpa only [m', Function.update_of_ne hi, one_mul, pow_one] using
          (hBound i).trans (Nat.le_succ _)

end ANT.Ch4

namespace ANT.Ch4.ScalarEuclid
open ANTLocal ANTLocal.IntRAM

def code (pc : ℕ) : Program :=
  [.branch .eq (.direct 1) (.constant 0) (pc + 7),
   .arithmetic .div (.direct 0) (.direct 1) (.direct 2),
   .arithmetic .mul (.direct 1) (.direct 2) (.direct 2),
   .arithmetic .sub (.direct 0) (.direct 2) (.direct 3),
   .arithmetic .add (.direct 1) (.constant 0) (.direct 0),
   .arithmetic .add (.direct 3) (.constant 0) (.direct 1),
   .branch .eq (.constant 0) (.constant 0) pc]

private def Frame (P : Program) (pc : ℕ) (C : Program) : Prop :=
  ∀ i < C.length, P.getD (pc + i) .halt = C.getD i .halt

private def Bounded (m : Memory) (bound : ℕ) : Prop :=
  ∀ i, (m i).natAbs ≤ bound

private def PrefixBound (P : Program) (s : State) (ticks bound : ℕ) : Prop :=
  ∀ elapsed ≤ ticks, ∀ v, run P s elapsed = some v → Bounded v.memory bound

private theorem bounded_update {m : Memory} {x : ℤ} {j bound : ℕ}
    (hm : Bounded m bound) (hx : x.natAbs ≤ bound) :
    Bounded (Function.update m j x) bound := by
  intro i
  by_cases eq : i = j
  · subst i; simpa using hx
  · simpa [Function.update_of_ne eq] using hm i

private theorem run_add (P : Program) (s : State) (m n : ℕ) :
    run P s (m + n) = (run P s m).bind (fun t => run P t n) := by
  induction n with
  | zero => cases run P s m <;> rfl
  | succ n ih => rw [Nat.add_succ, run, ih]; simp [Option.bind_assoc, run]

private theorem prefix_join {P : Program} {s t : State} {m n B : ℕ}
    (first : run P s m = some t) (before : PrefixBound P s m B)
    (after : PrefixBound P t n B) : PrefixBound P s (m + n) B := by
  intro k hk v hv
  by_cases h : k ≤ m
  · exact before k h v hv
  · have eq : k = m + (k-m) := by omega
    rw [eq, run_add, first] at hv
    exact after (k-m) (by omega) v hv

private theorem trace_two (a b : ℕ) : 2 ≤ (Euclid.trace a b).length := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases z : b = 0
    · subst b
      rw [Euclid.trace]
      simp
    · rw [Euclid.trace]
      simp only [z, ↓reduceDIte, List.length_cons, List.length_map]
      have := ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero z)) b
      omega

private theorem divisions_step (a b : ℕ) (nz : b ≠ 0) :
    Euclid.divisions a b = Euclid.divisions b (a % b) + 1 := by
  unfold Euclid.divisions
  rw [Euclid.trace]
  simp only [nz, ↓reduceDIte, List.length_cons, List.length_map]
  have := trace_two b (a % b)
  omega

private def u2 (m : Memory) (a b : ℕ) : Memory :=
  Function.update m 2 (a/b : ℕ)

private def u3 (m : Memory) (a b : ℕ) : Memory :=
  Function.update (u2 m a b) 2 (b * (a/b) : ℕ)

private def u4 (m : Memory) (a b : ℕ) : Memory :=
  Function.update (u3 m a b) 3 (a % b : ℕ)

private def u5 (m : Memory) (a b : ℕ) : Memory :=
  Function.update (u4 m a b) 0 b

private def u6 (m : Memory) (a b : ℕ) : Memory :=
  Function.update (u5 m a b) 1 (a % b : ℕ)

private theorem nonzero_steps (P : Program) (pc a b bound : ℕ) (m : Memory)
    (loc : Frame P pc (code pc)) (ha : m 0 = a) (hb : m 1 = b) (pos : 0 < b)
    (bk : Bounded m bound) :
    run P ⟨pc, m⟩ 7 = some ⟨pc, u6 m a b⟩ ∧
    PrefixBound P ⟨pc, m⟩ 7 bound ∧
    (u6 m a b) 0 = b ∧ (u6 m a b) 1 = a % b ∧
    ∀ (i : ℕ), 4 ≤ i → u6 m a b i = m i := by
  have ba : a ≤ bound := by simpa [ha] using bk 0
  have bb : b ≤ bound := by simpa [hb] using bk 1
  have rem_eq : (a:ℤ) - (b:ℤ) * (a/b:ℕ) = ((a % b:ℕ):ℤ) := by
    have eq : ((a % b:ℕ):ℤ) + (b:ℤ) * (a/b:ℕ) = (a:ℤ) := by exact_mod_cast Nat.mod_add_div a b
    omega
  push_cast at rem_eq
  have W0 := loc 0 (by simp [code])
  have W1 := loc 1 (by simp [code])
  have W2 := loc 2 (by simp [code])
  have W3 := loc 3 (by simp [code])
  have W4 := loc 4 (by simp [code])
  have W5 := loc 5 (by simp [code])
  have W6 := loc 6 (by simp [code])
  have next1 : step P ⟨pc, m⟩ = some ⟨pc + 1, m⟩ := by
    have get : P.getD pc .halt = (code pc).getD 0 .halt := by simpa only [Nat.add_zero] using W0
    rw [step, get]
    simp [code, IntRAM.read, comparison, hb, pos.ne']
  have next2 : step P ⟨pc + 1, m⟩ = some ⟨pc + 2, u2 m a b⟩ := by
    rw [step, W1]
    simp [code, IntRAM.read, address, arithmetic, ha, hb, pos.ne', u2,
      Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg b), Int.natCast_ediv]
  have next3 : step P ⟨pc + 2, u2 m a b⟩ = some ⟨pc + 3, u3 m a b⟩ := by
    rw [step, W2]
    simp [code, IntRAM.read, address, arithmetic, u2, u3, hb, Int.natCast_mul]
  have next4 : step P ⟨pc + 3, u3 m a b⟩ = some ⟨pc + 4, u4 m a b⟩ := by
    rw [step, W3]
    simp [code, IntRAM.read, address, arithmetic, u2, u3, u4, ha, rem_eq, Int.natCast_mul]
  have next5 : step P ⟨pc + 4, u4 m a b⟩ = some ⟨pc + 5, u5 m a b⟩ := by
    rw [step, W4]
    simp [code, IntRAM.read, address, arithmetic, u2, u3, u4, u5, hb]
  have next6 : step P ⟨pc + 5, u5 m a b⟩ = some ⟨pc + 6, u6 m a b⟩ := by
    rw [step, W5]
    simp [code, IntRAM.read, address, arithmetic, u5, u4, u6]
  have next7 : step P ⟨pc + 6, u6 m a b⟩ = some ⟨pc, u6 m a b⟩ := by
    rw [step, W6]
    simp [code, IntRAM.read, comparison]
  have run1 : run P ⟨pc, m⟩ 1 = some ⟨pc + 1, m⟩ := next1
  have run2 : run P ⟨pc, m⟩ 2 = some ⟨pc + 2, u2 m a b⟩ := by rw [run, run1]; exact next2
  have run3 : run P ⟨pc, m⟩ 3 = some ⟨pc + 3, u3 m a b⟩ := by rw [run, run2]; exact next3
  have run4 : run P ⟨pc, m⟩ 4 = some ⟨pc + 4, u4 m a b⟩ := by rw [run, run3]; exact next4
  have run5 : run P ⟨pc, m⟩ 5 = some ⟨pc + 5, u5 m a b⟩ := by rw [run, run4]; exact next5
  have run6 : run P ⟨pc, m⟩ 6 = some ⟨pc + 6, u6 m a b⟩ := by rw [run, run5]; exact next6
  have run7 : run P ⟨pc, m⟩ 7 = some ⟨pc, u6 m a b⟩ := by rw [run, run6]; exact next7
  have bound₂ : Bounded (u2 m a b) bound := bounded_update (x:=((a / b : ℕ) : ℤ)) bk (by
    simpa only [Int.natAbs_natCast] using (Nat.div_le_self a b).trans ba)
  have bound₃ : Bounded (u3 m a b) bound := bounded_update (x:=((b * (a / b) : ℕ) : ℤ)) bound₂ (by
    simpa only [Int.natAbs_natCast, Nat.mul_comm b] using (Nat.mul_div_le a b).trans ba)
  have bound₄ : Bounded (u4 m a b) bound := bounded_update (x:=((a % b : ℕ) : ℤ)) bound₃ (by
    simpa only [Int.natAbs_natCast] using (Nat.mod_le a b).trans ba)
  have bound₅ : Bounded (u5 m a b) bound := bounded_update (x:=(b:ℤ)) bound₄ (by simpa only [Int.natAbs_natCast] using bb)
  have bound₆ : Bounded (u6 m a b) bound := bounded_update (x:=((a % b : ℕ) : ℤ)) bound₅ (by
    simpa only [Int.natAbs_natCast] using (Nat.mod_le a b).trans ba)
  refine ⟨run7, ?_, by simp [u6, u5], by simp [u6], ?_⟩
  · intro j hj v hv
    interval_cases j
    · cases hv; exact bk
    · rw [run1] at hv; cases hv; exact bk
    · rw [run2] at hv; cases hv; exact bound₂
    · rw [run3] at hv; cases hv; exact bound₃
    · rw [run4] at hv; cases hv; exact bound₄
    · rw [run5] at hv; cases hv; exact bound₅
    · rw [run6] at hv; cases hv; exact bound₆
    · rw [run7] at hv; cases hv; exact bound₆
  · intro i hi
    simp [u6, u5, u4, u3, u2, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]

/-- The embedded Euclidean loop uses seven instructions per genuine
division and one final branch. When both inputs fit in scalar cells,
all its intermediate values stay in the initial cell bound. -/
theorem scalar_gcd_run (P : Program) (pc a b bound : ℕ) (m : Memory)
    (loc : ∀ i < (code pc).length, P.getD (pc + i) .halt = (code pc).getD i .halt)
    (ha : m 0 = a) (hb : m 1 = b) (bk : ∀ i, (m i).natAbs ≤ bound) :
    ∃ out, run P ⟨pc, m⟩ (7 * Euclid.divisions a b + 1) = some ⟨pc + 7, out⟩ ∧
      out 0 = Nat.gcd a b ∧ out 1 = 0 ∧ (∀ (i : ℕ), 4 ≤ i → out i = m i) ∧
      ∀ elapsed ≤ 7 * Euclid.divisions a b + 1, ∀ v, run P ⟨pc, m⟩ elapsed = some v →
        ∀ i, (v.memory i).natAbs ≤ bound := by
  induction b using Nat.strong_induction_on generalizing a m with
  | h b ih =>
    by_cases z : b = 0
    · subst b
      have d : Euclid.divisions a 0 = 0 := by unfold Euclid.divisions; rw [Euclid.trace]; simp
      have r : run P ⟨pc, m⟩ 1 = some ⟨pc + 7, m⟩ := by
        have get := loc 0 (by simp [code])
        simp only [Nat.add_zero, code, List.getD_cons_zero] at get
        change step P ⟨pc, m⟩ = some ⟨pc + 7, m⟩
        rw [step, get]
        simp [IntRAM.read, comparison, hb]
      refine ⟨m, by simpa only [d, Nat.mul_zero, Nat.zero_add] using r,
        by simpa using ha, by simpa using hb, fun i _ => rfl, ?_⟩
      intro j hj v hv
      rw [d] at hj
      have hj' : j ≤ 1 := by omega
      interval_cases j
      · cases hv; exact bk
      · rw [r] at hv; cases hv; exact bk
    · have pos := Nat.pos_of_ne_zero z
      obtain ⟨r, pref, v0, v1, frame⟩ := nonzero_steps P pc a b bound m loc ha hb pos bk
      have nextBound := pref 7 le_rfl _ r
      obtain ⟨u, runU, ugcd, uz, uf, ub⟩ := ih (a % b) (Nat.mod_lt a pos) b _ v0 v1 nextBound
      have tt : 7 * Euclid.divisions a b + 1 = 7 + (7 * Euclid.divisions b (a % b) + 1) := by
        rw [divisions_step a b z]; omega
      have g : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b)]
      refine ⟨u, ?_, g ▸ ugcd, uz, fun i hi => (uf i hi).trans (frame i hi), ?_⟩
      · rw [tt, run_add, r]; exact runU
      · rw [tt]; exact prefix_join r pref ub


/-- Read a little-endian input array from its high end. Each column
reduces the doubled remainder plus one bit before advancing. -/
def remainderCode (pc : ℕ) : Program :=
  [.branch .eq (.direct 4) (.direct 5) (pc + 8),
   .arithmetic .sub (.direct 4) (.constant 1) (.direct 4),
   .arithmetic .add (.direct 0) (.direct 0) (.direct 2),
   .arithmetic .add (.direct 2) (.indirect 4) (.direct 2),
   .arithmetic .div (.direct 2) (.direct 1) (.direct 3),
   .arithmetic .mul (.direct 3) (.direct 1) (.direct 3),
   .arithmetic .sub (.direct 2) (.direct 3) (.direct 0),
   .branch .eq (.constant 0) (.constant 0) pc]

private theorem read_high_digit (P : Program) (pc low k a b bit bound : ℕ) (m : Memory)
    (loc : Frame P pc (remainderCode pc)) (sep : 6 ≤ low)
    (hm4 : m 4 = (low + k + 1 : ℕ)) (hm5 : m 5 = low) (hm0 : m 0 = a) (hm1 : m 1 = b)
    (hd : m (low + k) = bit) (lt : a < b) (hbit : bit < 2)
    (bw : 2 * b ≤ bound) (safe : Bounded m bound) :
    ∃ out, run P ⟨pc, m⟩ 8 = some ⟨pc, out⟩ ∧ out 0 = ((2 * a + bit) % b : ℕ) ∧
      out 1 = b ∧ out 4 = (low + k : ℕ) ∧ out 5 = low ∧
      (∀ i, 6 ≤ i → out i = m i) ∧ PrefixBound P ⟨pc, m⟩ 8 bound := by
  let z := 2 * a + bit
  have zB : z ≤ bound := by dsimp [z]; omega
  have hB : 0 < b := by omega
  have pm : (m 4) ≠ m 5 := by rw [hm4, hm5]; omega
  have ea : (low + k + 1:ℤ)-1 = ((low + k:ℕ):ℤ) := by push_cast; ring
  have remain : (z:ℤ)-(b:ℤ) * (z/b:ℕ) = ((z % b:ℕ):ℤ) := by
    have r : ((z % b:ℕ):ℤ) + (b:ℤ) * (z/b:ℕ) = (z:ℤ) := by exact_mod_cast Nat.mod_add_div z b
    omega
  push_cast at remain
  have pointer : low + k ≤ bound := by
    have H := safe 4
    rw [hm4, Int.natAbs_natCast] at H
    omega
  let m2 := Function.update m 4 ((low + k:ℕ):ℤ)
  let m3 := Function.update m2 2 ((2 * a:ℕ):ℤ)
  let m4 := Function.update m3 2 (z:ℤ)
  let m5 := Function.update m4 3 ((z/b:ℕ):ℤ)
  let m6 := Function.update m5 3 ((b * (z/b):ℕ):ℤ)
  let m7 := Function.update m6 0 ((z % b:ℕ):ℤ)
  have W0 := loc 0 (by simp [remainderCode])
  have W1 := loc 1 (by simp [remainderCode])
  have W2 := loc 2 (by simp [remainderCode])
  have W3 := loc 3 (by simp [remainderCode])
  have W4 := loc 4 (by simp [remainderCode])
  have W5 := loc 5 (by simp [remainderCode])
  have W6 := loc 6 (by simp [remainderCode])
  have W7 := loc 7 (by simp [remainderCode])
  have Wzero : P.getD pc .halt = (remainderCode pc).getD 0 .halt := by simpa only [Nat.add_zero] using W0
  have R1 : run P ⟨pc, m⟩ 1 = some ⟨pc + 1, m⟩ := by
    change step P ⟨pc, m⟩ = _
    rw [step, Wzero]
    simp [remainderCode, IntRAM.read, comparison, pm]
  have R2 : run P ⟨pc, m⟩ 2 = some ⟨pc + 2, m2⟩ := by
    rw [run, R1]
    change step P ⟨pc + 1, m⟩ = _
    rw [step, W1]
    simp [remainderCode, IntRAM.read, address, arithmetic, m2, hm4, ea]
  have R3 : run P ⟨pc, m⟩ 3 = some ⟨pc + 3, m3⟩ := by
    rw [run, R2]
    change step P ⟨pc + 2, m2⟩ = _
    rw [step, W2]
    simp [remainderCode, IntRAM.read, address, arithmetic, m3, m2, hm0, two_mul, Int.natCast_mul]
  have R4 : run P ⟨pc, m⟩ 4 = some ⟨pc + 4, m4⟩ := by
    rw [run, R3]
    change step P ⟨pc + 3, m3⟩ = _
    rw [step, W3]
    simp [remainderCode, IntRAM.read, address, arithmetic, m4, m3, m2, hd, z, show 0 ≤ (low:ℤ) + k by positivity, show ((low:ℤ) + k).toNat = low + k by omega, show low + k ≠ 2 by omega, show low + k ≠ 4 by omega]
  have R5 : run P ⟨pc, m⟩ 5 = some ⟨pc + 5, m5⟩ := by
    rw [run, R4]
    change step P ⟨pc + 4, m4⟩ = _
    rw [step, W4]
    simp [remainderCode, IntRAM.read, address, arithmetic, m5, m4, m3, m2, hm1, hB.ne', Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg b), Int.natCast_ediv]
  have R6 : run P ⟨pc, m⟩ 6 = some ⟨pc + 6, m6⟩ := by
    rw [run, R5]
    change step P ⟨pc + 5, m5⟩ = _
    rw [step, W5]
    simp [remainderCode, IntRAM.read, address, arithmetic, m6, m5, m4, m3, m2, hm1, Int.natCast_mul, mul_comm]
  have R7 : run P ⟨pc, m⟩ 7 = some ⟨pc + 7, m7⟩ := by
    rw [run, R6]
    change step P ⟨pc + 6, m6⟩ = _
    rw [step, W6]
    simp [remainderCode, IntRAM.read, address, arithmetic, m7, m6, m5, m4, m3, m2, remain, Int.natCast_mul]
  have R8 : run P ⟨pc, m⟩ 8 = some ⟨pc, m7⟩ := by
    rw [run, R7]
    change step P ⟨pc + 7, m7⟩ = _
    rw [step, W7]
    simp [remainderCode, IntRAM.read, address, arithmetic, m7, comparison]
  have B2 : Bounded m2 bound := bounded_update (x:=((low + k:ℕ):ℤ)) safe (by simpa only [Int.natAbs_natCast] using pointer)
  have B3 : Bounded m3 bound := bounded_update (x:=((2 * a:ℕ):ℤ)) B2 (by simpa only [Int.natAbs_natCast] using (show 2 * a ≤ bound by omega))
  have B4 : Bounded m4 bound := bounded_update (x:=(z:ℤ)) B3 (by simpa only [Int.natAbs_natCast] using zB)
  have B5 : Bounded m5 bound := bounded_update (x:=((z/b:ℕ):ℤ)) B4 (by simpa only [Int.natAbs_natCast] using (Nat.div_le_self z b).trans zB)
  have B6 : Bounded m6 bound := bounded_update (x:=((b * (z/b):ℕ):ℤ)) B5 (by simpa only [Int.natAbs_natCast] using (by simpa [Nat.mul_comm b] using (Nat.mul_div_le z b).trans zB))
  have B7 : Bounded m7 bound := bounded_update (x:=((z % b:ℕ):ℤ)) B6 (by simpa only [Int.natAbs_natCast] using (Nat.mod_le z b).trans zB)
  refine ⟨m7, R8, by simp [m7, z], by simp [m7, m6, m5, m4, m3, m2, hm1],
    by simp [m7, m6, m5, m4, m3, m2], by simp [m7, m6, m5, m4, m3, m2, hm5], ?_, ?_⟩
  · intro i hi
    simp [m7, m6, m5, m4, m3, m2, show i ≠ 0 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega]
  · intro i hi v hv
    interval_cases i
    · cases hv; exact safe
    · rw [R1] at hv; cases hv; exact safe
    · rw [R2] at hv; cases hv; exact B2
    · rw [R3] at hv; cases hv; exact B3
    · rw [R4] at hv; cases hv; exact B4
    · rw [R5] at hv; cases hv; exact B5
    · rw [R6] at hv; cases hv; exact B6
    · rw [R7] at hv; cases hv; exact B7
    · rw [R8] at hv; cases hv; exact B7

/-- The embedded digit scan handles a dividend of arbitrary width without
putting it in a single cell. Its memory bound is independent of the dividend
value, and its cost is one fixed-size block per digit. -/
theorem remainder_digits_run (P : Program) (pc low a b bound : ℕ) (m : Memory) (xs : List ℕ)
    (loc : ∀ i < (remainderCode pc).length, P.getD (pc + i) .halt = (remainderCode pc).getD i .halt)
    (sep : 6 ≤ low) (ini : a < b) (bb : 2 * b ≤ bound)
    (hm0 : m 0 = a) (hm1 : m 1 = b) (hm4 : m 4 = (low + xs.length : ℕ)) (hm5 : m 5 = low)
    (binary : ∀ x ∈ xs, x < 2) (atCells : ∀ i (hi : i < xs.length), m (low + i) = xs[i])
    (safe : ∀ i, (m i).natAbs ≤ bound) :
    ∃ out, run P ⟨pc, m⟩ (8 * xs.length + 1) = some ⟨pc + 8, out⟩ ∧
      out 0 = ((Nat.ofDigits 2 xs + 2^xs.length * a) % b : ℕ) ∧ out 1 = b ∧
      (∀ i, 6 ≤ i → out i = m i) ∧
      (∀ elapsed ≤ 8 * xs.length + 1, ∀ v, run P ⟨pc, m⟩ elapsed = some v →
        ∀ i, (v.memory i).natAbs ≤ bound) := by
  induction xs using List.reverseRecOn generalizing a m with
  | nil =>
    have get := loc 0 (by simp [remainderCode])
    simp only [Nat.add_zero, remainderCode, List.getD_cons_zero] at get
    have r : run P ⟨pc, m⟩ 1 = some ⟨pc + 8, m⟩ := by
      change step P ⟨pc, m⟩ = _
      rw [step, get]
      have eq : m 4 = m 5 := by simpa [hm5] using hm4
      simp [IntRAM.read, comparison, eq]
    refine ⟨m, by simpa using r, by simpa [Nat.ofDigits_nil, Nat.mod_eq_of_lt ini] using hm0, hm1,
      fun i _ => rfl, ?_⟩
    intro elapsed le v h
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at le
    interval_cases elapsed
    · cases h; exact safe
    · rw [r] at h; cases h; exact safe
  | append_singleton xs bit ih =>
    have p4 : m 4 = (low + xs.length + 1 : ℕ) := by
      simpa [Nat.add_assoc] using hm4
    have digit : m (low + xs.length) = bit := by
      simpa [List.getElem_append_right] using atCells xs.length (by simp)
    have dbin : bit < 2 := binary bit (by simp)
    obtain ⟨u, path, r0, r1, r4, r5, unchanged, pref⟩ :=
      read_high_digit P pc low xs.length a b bit bound m loc sep p4 hm5 hm0 hm1 digit ini dbin bb safe
    have ub := pref 8 le_rfl _ path
    let a' := (2 * a + bit) % b
    have a'lt : a'<b := Nat.mod_lt _ (by omega)
    have preserved (i : ℕ) (h : i < xs.length) : u (low + i) = xs[i] := by
      rw [unchanged _ (by omega)]
      rw [atCells i (by simp;omega), List.getElem_append_left h]
    obtain ⟨res, last, result, rb, frame, post⟩ := ih a' u a'lt r0 r1 r4 r5
      (fun x hx => binary x (List.mem_append_left _ hx)) preserved ub
    have clock : 8 * (xs++[bit]).length + 1 = 8 + (8 * xs.length + 1) := by
      simp [Nat.mul_succ]; omega
    have eqMod : (Nat.ofDigits 2 xs + 2^xs.length * a') % b =
        (Nat.ofDigits 2 (xs++[bit]) + 2^(xs++[bit]).length * a) % b := by
      unfold a'
      rw [Nat.add_mod (Nat.ofDigits 2 xs) (2^xs.length * ((2 * a + bit) % b)) b,
        Nat.mul_mod_mod, ← Nat.add_mod]
      rw [Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_append, List.length_singleton, pow_succ]
      congr 1
      ring
    refine ⟨res, ?_, result.trans (congrArg Int.ofNat eqMod), rb,
      fun i hi => (frame i hi).trans (unchanged i hi), ?_⟩
    · rw [clock, run_add, path]; exact last
    · rw [clock]; exact prefix_join path pref post

/-- Gcd with a digit-array dividend and a positive scalar divisor. Once the
scan is complete, both registers contain bounded integers and the scalar
Euclidean loop runs for precisely the divisions in that smaller instance. -/
theorem digit_array_gcd_run (P : Program) (pc low b bound : ℕ) (m : Memory) (xs : List ℕ)
    (readCode : ∀ i < (remainderCode pc).length, P.getD (pc + i) .halt = (remainderCode pc).getD i .halt)
    (gcdCode : ∀ i < (code (pc + 8)).length, P.getD (pc + 8 + i) .halt = (code (pc + 8)).getD i .halt)
    (sep : 6 ≤ low) (positive : 0 < b) (cap : 2 * b ≤ bound)
    (hm0 : m 0 = 0) (hm1 : m 1 = b) (hm4 : m 4 = (low + xs.length : ℕ)) (hm5 : m 5 = low)
    (binary : ∀ x ∈ xs, x < 2) (atCells : ∀ i (hi : i < xs.length), m (low + i) = xs[i])
    (safe : ∀ i, (m i).natAbs ≤ bound) :
    let N := Nat.ofDigits 2 xs
    let ticks := (8 * xs.length + 1) + (7 * Euclid.divisions (N % b) b + 1)
    ∃ out, run P ⟨pc, m⟩ ticks = some ⟨pc + 8 + 7, out⟩ ∧
      out 0 = Nat.gcd N b ∧ out 1 = 0 ∧ (∀ i, 6 ≤ i → out i = m i) ∧
      ∀ elapsed ≤ ticks, ∀ v, run P ⟨pc, m⟩ elapsed = some v → ∀ i, (v.memory i).natAbs ≤ bound := by
  dsimp
  obtain ⟨u, path, r0, r1, unchanged, pref⟩ := remainder_digits_run P pc low 0 b bound m xs
    readCode sep positive cap (by simpa using hm0) hm1 hm4 hm5 binary atCells safe
  have remEq : u 0 = (Nat.ofDigits 2 xs % b : ℕ) := by simpa using r0
  have ub := pref (8 * xs.length + 1) le_rfl _ path
  obtain ⟨v, runv, gcd, stop, frame, post⟩ :=
    scalar_gcd_run P (pc + 8) (Nat.ofDigits 2 xs % b) b bound u gcdCode remEq r1 ub
  refine ⟨v, ?_, ?_, stop, fun i hi => (frame i (by omega)).trans (unchanged i hi), prefix_join path pref post⟩
  · rw [run_add, path]; exact runv
  · rw [gcd, ← Nat.gcd_rec, Nat.gcd_comm]

end ANT.Ch4.ScalarEuclid

end
